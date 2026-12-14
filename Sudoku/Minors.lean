module

public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin

/-! # Permanent expansion and the effect of changing one column

Move the deleted indices to zero by swaps. In this ordering, the minor
deleting row `i.succ` and the minor deleting row zero differ only at row `i`.
-/

namespace Sudoku
@[expose] public section
open Equiv Finset Matrix
variable {R : Type*} {n : ℕ}

abbrev Square (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R

def minor (A : Square R (n + 1)) (i j : Fin (n + 1)) : Square R n :=
  A.submatrix (fun r ↦ swap 0 i r.succ) (fun c ↦ swap 0 j c.succ)

theorem minor_row_eq (A : Square R (n + 1)) (i : Fin n) (j : Fin (n + 1))
    {r : Fin n} (hr : r ≠ i) (c : Fin n) :
    minor A i.succ j r c = minor A 0 j r c := by
  have h : r.succ ≠ i.succ := fun he ↦ hr (Fin.succ_injective n he)
  simp [minor, swap_apply_of_ne_of_ne r.succ_ne_zero h]

theorem minor_eq_of_column {A B : Square R (n + 1)} {j : Fin (n + 1)}
    (h : ∀ r c, c ≠ j → A r c = B r c) (i : Fin (n + 1)) :
    minor A i j = minor B i j := by
  ext r c
  apply h
  exact fun he ↦ c.succ_ne_zero ((swap 0 j).injective (he.trans (swap_apply_left 0 j).symm))

section
variable [CommSemiring R]

private theorem expand_zero (A : Square R (n + 1)) :
    A.permanent = ∑ i, A i 0 * (minor A i 0).permanent := by
  unfold Matrix.permanent
  rw [← Perm.decomposeFin.symm.sum_comp (fun σ : Perm (Fin (n + 1)) ↦ ∏ i, A (σ i) i),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_succ]
  simp [minor]

theorem expand_column (A : Square R (n + 1)) (j : Fin (n + 1)) :
    A.permanent = ∑ i, A i j * (minor A i j).permanent := by
  rw [← permanent_permute_rows (swap 0 j) A, expand_zero]
  simp [minor, submatrix_submatrix, Function.comp_def]

theorem expand_change {A B : Square R (n + 1)} {j : Fin (n + 1)}
    (h : ∀ r c, c ≠ j → A r c = B r c) :
    B.permanent = ∑ i, B i j * (minor A i j).permanent := by
  rw [expand_column B j]
  simp_rw [minor_eq_of_column h]

end

theorem permanent_ratio [Field R] {A B : Square R (n + 1)} {j : Fin (n + 1)}
    (h : ∀ r c, c ≠ j → A r c = B r c) (ha : A.permanent ≠ 0) :
    B.permanent / A.permanent - 1 =
      (∑ i, (B i j - A i j) * (minor A i j).permanent) / A.permanent := by
  rw [div_sub_one ha, expand_change h, expand_column A j, ← sum_sub_distrib]
  simp_rw [sub_mul]

end
end Sudoku
