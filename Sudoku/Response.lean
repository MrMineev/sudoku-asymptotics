module

public import Sudoku.MeanExchange
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # First variation in an arbitrary, not necessarily centred, direction -/

namespace Sudoku
@[expose] public section
open Finset Matrix
noncomputable section
variable {n : ℕ} {L : ℝ}

def response (A V : Square ℂ n) : ℂ :=
  (∑ j, (A.updateCol j (fun i ↦ V i j)).permanent) / A.permanent

theorem permanent_derivative {A : ℝ → Square ℂ n} {V : Square ℂ n} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ A s i j) (V i j) t)
    (hp : (A t).permanent ≠ 0) :
    HasDerivAt (fun s ↦ (A s).permanent) ((A t).permanent * response (A t) V) t := by
  rw [response, mul_div_cancel₀ _ hp]
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Equiv.Perm (Fin n))))
    (fun σ _ ↦ HasDerivAt.fun_finsetProd (u := univ) (fun j _ ↦ h (σ j) j))
  apply hd.congr_deriv
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold Matrix.permanent
  apply sum_congr rfl
  intro σ _
  rw [← prod_erase_mul _ _ (mem_univ j), updateCol_self, smul_eq_mul]
  congr 1
  exact prod_congr rfl fun k hk ↦ (updateCol_ne (ne_of_mem_erase hk)).symm

def Regular (A : Square ℂ n) (L : ℝ) := Mild A ((n : ℝ) / 128) L 0

theorem Regular.nonzero {A : Square ℂ n} (ha : Regular A L) : A.permanent ≠ 0 := by
  apply permanent_ne_zero_of_means
  · intro i; linarith [ha.budget.rows i]
  · intro j; linarith [ha.budget.cols j]

private theorem entry_response {A : Square ℂ (n + 1)} {D : ℝ}
    (ha : Mild A (((n+1:ℕ):ℝ)/128) L D)
    (i j : Fin (n + 1)) :
    ‖((n + 1 : ℕ) : ℂ) ^ 2 * ((minor A i j).permanent / A.permanent) -
      ((n + 1 : ℕ) : ℂ)‖ ≤ 196608 * L + 196736 * D := by
  have hp : A.permanent ≠ 0 := permanent_ne_zero_of_means
    (fun i ↦ by linarith [ha.budget.rows i]) (fun j ↦ by linarith [ha.budget.cols j])
  have h := residual_minor_error ha (by ring) i j
  rw [show ((n + 1 : ℕ) : ℂ) ^ 2 * ((minor A i j).permanent / A.permanent) -
      ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) *
      (((n + 1 : ℕ) : ℂ) * (minor A i j).permanent - A.permanent) / A.permanent by
      field_simp, norm_div, norm_mul, Complex.norm_natCast]
  exact (div_le_iff₀ (norm_pos_iff.mpr hp)).mpr h

theorem residual_response {A : Square ℂ n} {D : ℝ}
    (ha : Mild A ((n:ℝ)/128) L D) (V : Square ℂ n) :
    ‖(n : ℂ) ^ 2 * response A V - (n : ℂ) * ∑ j, ∑ i, V i j‖ ≤
      (196608 * L + 196736 * D) * ∑ j, ∑ i, ‖V i j‖ := by
  cases n
  · simp
  rename_i n
  have h (j) : (A.updateCol j (fun i ↦ V i j)).permanent =
      ∑ i, V i j * (minor A i j).permanent := by
    rw [expand_change (A := A) (j := j) (fun _ _ hk ↦ (updateCol_ne hk).symm)]
    simp
  simp only [response, h, div_eq_mul_inv, sum_mul, mul_sum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  have he := entry_response ha i j
  apply le_trans _ (mul_le_mul_of_nonneg_right he (norm_nonneg (V i j)))
  rw [← norm_mul]
  exact le_of_eq (congrArg norm (by simp only [div_eq_mul_inv]; ring))

theorem response_bound {A : Square ℂ n} (ha : Regular A L) (V : Square ℂ n) :
    ‖(n : ℂ) ^ 2 * response A V - (n : ℂ) * ∑ j, ∑ i, V i j‖ ≤
      196608 * L * ∑ j, ∑ i, ‖V i j‖ := by
  simpa using residual_response ha V

end
end
end Sudoku
