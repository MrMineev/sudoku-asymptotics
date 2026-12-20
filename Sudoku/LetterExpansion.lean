module

public import Sudoku.SymbolDecay

/-! # Expansion about the requested letter

Move the compared deletion to the pivot by a swap. The smaller matrix
changes in just one line, so its difference uses common two-line minors.
-/

namespace Sudoku.Network
@[expose] public section
open Equiv Matrix Finset
noncomputable section
variable {n : ℕ}

theorem skip_inj (i : Fin (n+1)) : Function.Injective (skip i) :=
  fun _ _ h ↦ Fin.succ_injective _ ((swap 0 i).injective h)

private def pinned (A : Square ℂ n) (y j : Fin n) : Square ℂ n :=
  .of fun i l ↦ if l = j then if i = y then 1 else 0 else A i l

private theorem pinned_perm (A : Square ℂ (n+1)) (y j : Fin (n+1)) :
    (pinned A y j).permanent = (minor A y j).permanent := by
  rw [expand_change (A := A) (j := j) (fun i l hl ↦ by simp [pinned,hl])]
  simp [pinned]

theorem minor_swap (A : Square ℂ (n+1)) (y z j : Fin (n+1)) :
    (minor (A.submatrix (swap y z) id) y j).permanent = (minor A z j).permanent := by
  rw [← pinned_perm,← pinned_perm]
  have he : pinned (A.submatrix (swap y z) id) y j =
      (pinned A z j).submatrix (swap y z) id := by
    ext i l
    have h : swap y z i = z ↔ i = y := by
      rw [← (swap y z).injective.eq_iff (a := i) (b := y),swap_apply_left]
    simp [pinned,h]
  rw [he,permanent_permute_cols]

theorem row_difference {A B : Square ℂ (n+1)} (i : Fin (n+1))
    (h : ∀ r c, r ≠ i → A r c = B r c) :
    B.permanent - A.permanent =
      ∑ j, (B i j - A i j) * (minor A i j).permanent := by
  rw [← permanent_transpose B,← permanent_transpose A,
    expand_change (A := Aᵀ) (B := Bᵀ) (j := i) (fun r c he ↦ h c r he),
    expand_column Aᵀ i,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sub_mul,show minor Aᵀ j i = (minor A i j)ᵀ from rfl,permanent_transpose]
  rfl

theorem minor_difference (A : Square ℂ (n+2)) (y j : Fin (n+2)) (r : Fin (n+1)) :
    (minor A (skip y r) j).permanent - (minor A y j).permanent =
      ∑ l, (A y (skip j l) - A (skip y r) (skip j l)) *
        (minor (minor A y j) r l).permanent := by
  rw [← minor_swap A y (skip y r)]
  let B := A.submatrix (swap y (skip y r)) id
  have he (a b) (h : a ≠ r) : minor A y j a b = minor B y j a b := by
    change A (skip y a) (skip j b) = A (swap y (skip y r) (skip y a)) (skip j b)
    rw [swap_apply_of_ne_of_ne (skip_ne y a) (fun e ↦ h (skip_inj y e))]
  rw [row_difference r he]
  apply sum_congr rfl
  intro l _
  have hh : minor B y j r l = A y (skip j l) :=
    congrArg (fun a ↦ A a (skip j l)) (swap_apply_right y (skip y r))
  rw [hh]
  rfl

theorem letter_expansion (A : Square ℂ (n+2)) (y j : Fin (n+2)) :
    A.permanent = (∑ z, A z j) * (minor A y j).permanent +
      ∑ r, A (skip y r) j * ∑ l, (A y (skip j l) - A (skip y r) (skip j l)) *
        (minor (minor A y j) r l).permanent := by
  simp_rw [← minor_difference]
  rw [expand_column A j,sum_skip y,sum_skip y (fun z ↦ A z j)]
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem letter_bound (A : Square ℂ (n+2)) (y j : Fin (n+2)) :
    ‖A.permanent‖ ≤ ‖∑ z, A z j‖ * ‖(minor A y j).permanent‖ +
      ∑ r, ‖A (skip y r) j‖ * ∑ l, ‖A y (skip j l) - A (skip y r) (skip j l)‖ *
        ‖(minor (minor A y j) r l).permanent‖ := by
  rw [letter_expansion A y j]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  refine add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ ?_))
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [norm_mul] using norm_sum_le univ (fun l ↦
    (A y (skip j l) - A (skip y r) (skip j l)) * (minor (minor A y j) r l).permanent)

end
end
end Sudoku.Network
