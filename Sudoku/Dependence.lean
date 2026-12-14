module

public import Sudoku.Bands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The dependence factor, defined without using the Sudoku count -/

namespace Sudoku
@[expose] public section
open SudokuTarget Finset
open scoped Classical
noncomputable section

variable {m : ℕ}

theorem skeleton_pos (m : ℕ) [NeZero m] : 0 < skeletonCount m := by
  have h := band_pos m
  rw [band_count] at h
  exact Nat.pos_of_ne_zero fun he ↦ by simp [he] at h

/-- The likelihood ratio of a uniform skeleton to `m` independent uniform words. -/
def density (x : Fin m → X m) : ℝ :=
  if IsSkeleton x then (Fintype.card (X m) : ℝ) ^ m / skeletonCount m else 0

theorem sum_density (m : ℕ) [NeZero m] :
    ∑ x : Fin m → X m, density x = (Fintype.card (X m) : ℝ) ^ m := by
  have ht : (skeletonCount m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (skeleton_pos m)).ne'
  have hc : (univ.filter (IsSkeleton (m := m))).card = skeletonCount m :=
    (Fintype.card_subtype _).symm
  simp only [density, ← sum_filter, sum_const, nsmul_eq_mul, hc]
  field_simp

theorem density_scale (m : ℕ) [NeZero m] :
    (Fintype.card (X m) : ℝ) ^ m / skeletonCount m =
      ((m ^ 2).factorial : ℝ) ^ m / bandCount m := by
  have ht : (skeletonCount m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (skeleton_pos m)).ne'
  have hf : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  rw [band_count, ← card_words]
  push_cast
  rw [mul_pow, ← pow_mul, ← sq]
  field_simp

def weight (a : Board m) : ℝ :=
  (∏ i, density fun j ↦ xWord (a i j)) * (∏ j, density fun i ↦ yWord (a i j))

/-- Expectation over independent uniform box bijections. The two words of
each box are coupled, whereas distinct boxes are independent. -/
def Q (m : ℕ) : ℝ := (∑ a : Board m, weight a) / Fintype.card (Board m)

theorem weight_eq (a : Board m) [NeZero m] :
    weight a = if Good a then
      (((m ^ 2).factorial : ℝ) ^ m / bandCount m) ^ (2 * m) else 0 := by
  unfold weight density
  rw [prod_ite_zero, prod_ite_zero, density_scale]
  simp only [mem_univ, forall_const, prod_const, card_univ, Fintype.card_fin]
  have hg : Good a ↔ (∀ i, IsSkeleton fun j ↦ xWord (a i j)) ∧
      (∀ j, IsSkeleton fun i ↦ yWord (a i j)) := Iff.rfl
  rw [mul_comm 2, pow_mul]
  by_cases hr : ∀ i, IsSkeleton fun j ↦ xWord (a i j) <;>
    by_cases hc : ∀ j, IsSkeleton fun i ↦ yWord (a i j) <;> simp [hg, hr, hc, sq]

theorem Q_eq (m : ℕ) [NeZero m] :
    Q m = (count m : ℝ) * (((m ^ 2).factorial : ℝ) ^ (m ^ 2)) /
      (bandCount m : ℝ) ^ (2 * m) := by
  have hf : ((m ^ 2).factorial : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hb : (bandCount m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (band_pos m)).ne'
  simp only [Q, weight_eq, ← sum_filter, sum_const, nsmul_eq_mul, ← count_eq, card_board,
    Nat.cast_pow, div_pow, ← pow_mul]
  rw [show m * (2 * m) = m ^ 2 * 2 by ring, pow_mul, sq (((m ^ 2).factorial : ℝ) ^ (m ^ 2))]
  field_simp

/-- Exact enumeration, before any limiting estimates. -/
theorem count_exact (m : ℕ) [NeZero m] :
    (count m : ℝ) = (bandCount m : ℝ) ^ (2 * m) /
      ((m ^ 2).factorial : ℝ) ^ (m ^ 2) * Q m := by
  have hf : ((m ^ 2).factorial : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hb : (bandCount m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (band_pos m)).ne'
  rw [Q_eq]
  field_simp

end
end
end Sudoku
