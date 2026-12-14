module

public import Sudoku.Minors
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation by swapping a pair of columns

Average the two Laplace expansions before taking norms. The surviving
minor is identical and the gain is quadratic in the rectangle defect.
-/

namespace Sudoku
@[expose] public section
open Equiv Finset Matrix
noncomputable section
variable {n : ℕ}

def skip (i : Fin (n + 1)) (r : Fin n) := swap 0 i r.succ

theorem skip_ne (i : Fin (n + 1)) (r : Fin n) : skip i r ≠ i :=
  fun h ↦ r.succ_ne_zero ((swap 0 i).injective (h.trans (swap_apply_left 0 i).symm))

theorem sum_skip {R : Type*} [AddCommMonoid R] (i : Fin (n + 1)) (f : Fin (n + 1) → R) :
    ∑ k, f k = f i + ∑ r, f (skip i r) := by
  rw [← Equiv.sum_comp (swap 0 i) f, Fin.sum_univ_succ, swap_apply_left]
  rfl

def UnitPhase (A : Square ℂ n) : Prop := ∀ i j, ‖A i j‖ = 1

theorem UnitPhase.minor {A : Square ℂ (n + 1)} (h : UnitPhase A) (i j : Fin (n + 1)) :
    UnitPhase (Sudoku.minor A i j) := fun r c ↦ h (skip i r) (skip j c)

def defect (A : Square ℂ n) (i k j l : Fin n) :=
  ‖A i j * A k l - A i l * A k j‖ ^ 2

theorem defect_le {A : Square ℂ n} (h : UnitPhase A) (i k j l : Fin n) :
    defect A i k j l ≤ 4 := by
  have ht := norm_sub_le (A i j * A k l) (A i l * A k j)
  rw [norm_mul, norm_mul, h, h, h, h] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (by norm_num)

private theorem pair_bound {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(x + y) / 2‖ ≤ 1 - ‖x - y‖ ^ 2 / 8 := by
  have he : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    rw [← Complex.sq_norm, ← Complex.sq_norm, hx, hy]
    ring
  rw [norm_div, Complex.norm_ofNat]
  nlinarith [sq_nonneg (‖x + y‖ - 2)]

private theorem expand_pair (A : Square ℂ (n + 2)) (j : Fin (n + 2)) (l : Fin (n + 1)) :
    A.permanent = ∑ i, ∑ k,
      A i j * A (skip i k) (skip j l) * (minor (minor A i j) k l).permanent := by
  rw [expand_column A j]
  apply sum_congr rfl
  intro i _
  rw [expand_column _ l, mul_sum]
  simp only [mul_assoc]
  rfl

theorem swap_expansion (A : Square ℂ (n + 2)) (j : Fin (n + 2)) (l : Fin (n + 1)) :
    A.permanent = ∑ i, ∑ k,
      ((A i j * A (skip i k) (skip j l) + A i (skip j l) * A (skip i k) j) / 2) *
        (minor (minor A i j) k l).permanent := by
  let B := A.submatrix id (swap j (skip j l))
  have he (i k) : minor (minor B i j) k l = minor (minor A i j) k l := by
    ext r c
    have h₁ := skip_ne j (skip l c)
    have h₂ : skip j (skip l c) ≠ skip j l := fun h ↦
      skip_ne l c (Fin.succ_injective _ ((swap 0 j).injective h))
    exact congrArg (A (skip i (skip k r))) (swap_apply_of_ne_of_ne h₁ h₂)
  calc
    _ = (A.permanent + B.permanent) / 2 := by
      rw [show B.permanent = A.permanent from permanent_permute_rows _ _]; ring
    _ = _ := by
      rw [expand_pair A j l, expand_pair B j l, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib, sum_mul]
      apply sum_congr rfl
      intro k _
      rw [he, show B i j = A i (skip j l) from congrArg (A i) (swap_apply_left _ _),
        show B (skip i k) (skip j l) = A (skip i k) j from
          congrArg (A (skip i k)) (swap_apply_right _ _)]
      ring

theorem swap_bound {A : Square ℂ (n + 2)} (h : UnitPhase A) (j : Fin (n + 2))
    (l : Fin (n + 1)) :
    ‖A.permanent‖ ≤ ∑ i, ∑ k, (1 - defect A i (skip i k) j (skip j l) / 8) *
      ‖(minor (minor A i j) k l).permanent‖ := by
  rw [swap_expansion A j l]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (pair_bound (by rw [norm_mul, h, h, one_mul])
    (by rw [norm_mul, h, h, one_mul])) (norm_nonneg _)

end
end
end Sudoku
