module

public import Sudoku.RectangleStack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact reduction to one stack and the mean of a product of densities -/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h : ℕ}

def scale (m k h : ℕ) : ℝ := U m k h / (Fintype.card (X m) : ℝ)^k

def stackDensity (f : Fin h × Fin m → Symbol m) (y : Fin k → X m) : ℝ :=
  if Admissible f y then (scale m k h)⁻¹ else 0

theorem sum_stackDensity (hh : h ≤ m) (hk : k ≤ m) (hl : h = 0 ∨ k < m) [NeZero m]
    (f : Fin h × Fin m → Symbol m) (hf : Function.Injective f) :
    ∑ y : Fin k → X m, stackDensity f y = (Fintype.card (X m) : ℝ)^k := by
  have he : (univ.filter fun y : Fin k → X m ↦ Admissible f y).card = U m k h :=
    (Fintype.card_subtype _).symm.trans (stacks_eq hh f hf)
  have hu := (Nat.cast_pos (α := ℝ)).mpr (U_pos hh hk hl)
  simp only [stackDensity, ← sum_filter, sum_const, nsmul_eq_mul, he, scale, inv_div]
  field_simp

def weight (a : Top m k) (b : Strip m h) : ℝ :=
  (∏ i, density fun j ↦ xWord (a i j)) *
  (∏ j, stackDensity (selected b j) fun i ↦ yWord (a i j))

def Q (m k h : ℕ) : ℝ :=
  (∑ b : Bottom m h, ∑ a : Top m k, weight a b.val) /
    (Fintype.card (Top m k) * (Fintype.card (Bottom m h) : ℝ))

theorem card_top (m k : ℕ) :
    Fintype.card (Top m k) = ((m^2).factorial ^ m)^k := by
  simp [Top, Band, card_box]

theorem weight_eq (a : Top m k) (b : Strip m h) [NeZero m] :
    weight a b = if Good a b then
      Fintype.card (Top m k) / ((bandCount m : ℝ)^k * scale m k h ^ m) else 0 := by
  unfold weight density stackDensity
  rw [prod_ite_zero, prod_ite_zero, density_scale]
  simp only [mem_univ, forall_const, prod_const, card_univ, Fintype.card_fin]
  have hg : Good a b ↔ (∀ i, IsSkeleton fun j ↦ xWord (a i j)) ∧
      (∀ j, Admissible (selected b j) fun i ↦ yWord (a i j)) := Iff.rfl
  rw [if_congr hg rfl rfl, card_top]
  rw [ite_and]
  split_ifs <;> simp only [zero_mul, mul_zero, Nat.cast_pow, div_pow, inv_pow]
  ring

theorem count_exact (hh : h ≤ m) (hk : k ≤ m) (hl : h = 0 ∨ k < m) [NeZero m] :
    (count m k h : ℝ) = (bandCount m : ℝ)^k *
      ((m.factorial : ℝ)^(m*h) * T m h) * scale m k h ^ m * Q m k h := by
  have hx : 0 < (Fintype.card (X m) : ℝ) := by
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨xWord (reference m)⟩)
  have hs : 0 < scale m k h := div_pos (Nat.cast_pos.mpr (U_pos hh hk hl)) (pow_pos hx _)
  have ht := Nat.cast_pos (α := ℝ) |>.mpr (T_pos hh)
  have hb := Nat.cast_pos (α := ℝ) |>.mpr (band_pos m)
  have hf := Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos m)
  have ha : 0 < (Fintype.card (Top m k) : ℝ) := by
    rw [card_top]; exact Nat.cast_pos.mpr (pow_pos (pow_pos (Nat.factorial_pos _) _) _)
  simp only [Q, weight_eq, ← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← sum_mul, ← Nat.cast_sum, ← count_eq, bottom_card, Nat.cast_mul, Nat.cast_pow]
  field_simp

theorem count_strip (m h : ℕ) : count m 0 h = T m h * m.factorial ^ (m*h) := by
  have he (b : Bottom m h) : Fintype.card {a : Top m 0 // Good a b.val} = 1 := by
    have hg : ∀ a : Top m 0, Good a b.val := fun _ ↦
      ⟨fun i ↦ Fin.elim0 i, fun _ ↦ ⟨fun _ i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    simp [Fintype.card_subtype, hg, Top]
  rw [count_eq, ← bottom_card]
  simp [he]

end
end
end Sudoku.Rect
