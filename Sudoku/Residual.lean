module

public import Sudoku.Flatness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flatness with bounded row and column residuals

Deleting a row and column increases the bound on line sums of `A - J` by at
most `δ`. Instead of iterating a recurrence for suprema over minors, induct
on the dimension with this bound as a parameter.
-/

namespace Sudoku
@[expose] public section
open Finset Matrix
variable {n : ℕ} {δ D : ℝ}

structure Controlled (A : Square ℂ n) (δ D : ℝ) : Prop where
  near : Near A δ
  rows : ∀ i, ‖∑ j, (A i j - 1)‖ ≤ D
  cols : ∀ j, ‖∑ i, (A i j - 1)‖ ≤ D

theorem Controlled.transpose {A : Square ℂ n} (ha : Controlled A δ D) :
    Controlled Aᵀ δ D := ⟨ha.near.transpose, ha.cols, ha.rows⟩

theorem sum_delete (f : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ∑ r : Fin n, f (Equiv.swap 0 i r.succ) = (∑ r, f r) - f i := by
  rw [← Equiv.sum_comp (Equiv.swap 0 i) f, Fin.sum_univ_succ (fun r ↦ f (Equiv.swap 0 i r)),
    Equiv.swap_apply_left, add_sub_cancel_left]

theorem Controlled.minor {A : Square ℂ (n + 1)} (ha : Controlled A δ D)
    (i j : Fin (n + 1)) : Controlled (Sudoku.minor A i j) δ (D + δ) := by
  refine ⟨ha.near.minor i j, ?_, ?_⟩
  · intro r
    let k := Equiv.swap 0 i r.succ
    change ‖∑ c : Fin n, (A k (Equiv.swap 0 j c.succ) - 1)‖ ≤ _
    rw [sum_delete (fun c ↦ A k c - 1)]
    exact norm_sub_le_of_le (ha.rows k) (ha.near k j)
  · intro c
    let k := Equiv.swap 0 j c.succ
    change ‖∑ r : Fin n, (A (Equiv.swap 0 i r.succ) k - 1)‖ ≤ _
    rw [sum_delete (fun r ↦ A r k - 1)]
    exact norm_sub_le_of_le (ha.cols k) (ha.near i k)

private theorem ratio_step {a b z : Fin n → ℂ} (hn : 0 < n)
    (hd0 : 0 ≤ δ) (hd : δ ≤ 1 / 20) (hD : δ ≤ D)
    (ha : ∀ i, ‖a i - 1‖ ≤ δ) (hb : ∀ i, ‖b i - 1‖ ≤ δ)
    (hs : ‖∑ i, (b i - a i)‖ ≤ 2 * D)
    (hz : ∀ i, ‖z i - 1‖ ≤ 3 * δ) (hk : ∀ i, (n : ℝ) * ‖z i - 1‖ ≤ 13 * D) :
    (n : ℝ) * ‖(∑ i, b i * z i) / (∑ i, a i * z i) - 1‖ ≤ 5 * D := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hD0 := hd0.trans hD
  have hl := weighted_lower hd ha hz
  have hpos : 0 < ‖∑ i, a i * z i‖ := lt_of_lt_of_le (by positivity) hl
  have hκ (i : Fin n) : ‖z i - 1‖ ≤ 13 * D / n :=
    (le_div_iff₀ hn').mpr (by rw [mul_comm]; exact hk i)
  have he := weighted_change ha hb hκ
  rw [mul_left_comm (n : ℝ), mul_div_cancel₀ _ hn'.ne'] at he
  have hu : ‖(∑ i, b i * z i) - ∑ i, a i * z i‖ ≤ 5 * D * (79 / 100) := by
    nlinarith
  rw [div_sub_one (norm_pos_iff.mp hpos), norm_div, ← mul_div_assoc, div_le_iff₀ hpos]
  calc
    _ ≤ n * (5 * D * (79 / 100)) := mul_le_mul_of_nonneg_left hu hn'.le
    _ = 5 * D * (79 / 100 * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

/-- The factor `n` on the left yields an inverse-size saving for bounded residuals. -/
theorem controlled_column {A B : Square ℂ n} (ha : Controlled A δ D)
    (hb : Controlled B δ D) (hd : δ ≤ 1 / 20) (hD : δ ≤ D)
    (j : Fin n) (h : ∀ r c, c ≠ j → A r c = B r c) :
    (n : ℝ) * ‖B.permanent / A.permanent - 1‖ ≤ 5 * D := by
  induction n generalizing D with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    have hd0 := (norm_nonneg _).trans (ha.near j j)
    have hz := minor_flatness ha.near hd j
    have hk (i : Fin (n + 1)) :
        ((n + 1 : ℕ) : ℝ) * ‖minorRatio A j i - 1‖ ≤ 13 * D := by
      have hc : (n : ℝ) * ‖minorRatio A j i - 1‖ ≤ 5 * (D + δ) := by
        obtain rfl | hi := eq_or_ne i 0
        · rw [minorRatio, div_self (permanent_ne_zero (ha.near.minor 0 j) hd),
            sub_self, norm_zero, mul_zero]
          linarith
        obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        have hh := ih (ha.minor 0 j).transpose (ha.minor r.succ j).transpose
          (by linarith : δ ≤ D + δ) r (fun a b hne ↦ (minor_row_eq A r j hne a).symm)
        rw [permanent_transpose, permanent_transpose] at hh
        exact hh
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [hz i]
    have hs : ‖∑ i, (B i j - A i j)‖ ≤ 2 * D := by
      simp_rw [← sub_sub_sub_cancel_right (B _ j) (A _ j) 1]
      rw [sum_sub_distrib, two_mul]
      exact norm_sub_le_of_le (hb.cols j) (ha.cols j)
    have ht := ratio_step (Nat.succ_pos n) hd0 hd hD (fun i ↦ ha.near i j)
      (fun i ↦ hb.near i j) hs hz hk
    rw [normalized_expansion (A := A) (B := A) (j := j) (fun _ _ _ ↦ rfl),
      normalized_expansion h,
      div_div_div_cancel_right₀ (permanent_ne_zero (ha.near.minor 0 j) hd)] at ht
    exact ht

theorem controlled_row {A B : Square ℂ n} (ha : Controlled A δ D)
    (hb : Controlled B δ D) (hd : δ ≤ 1 / 20) (hD : δ ≤ D)
    (i : Fin n) (h : ∀ r c, r ≠ i → A r c = B r c) :
    (n : ℝ) * ‖B.permanent / A.permanent - 1‖ ≤ 5 * D := by
  simpa using controlled_column ha.transpose hb.transpose hd hD i (fun r c ↦ h c r)

end
end Sudoku
