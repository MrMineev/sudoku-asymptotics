module

public import Sudoku.MeanVariation
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith

/-! # Integrating the Frobenius bound with sparse large entries -/

namespace Sudoku.Mean
@[expose] public section
open Finset Matrix Set
noncomputable section
variable {m : ℕ}

def deviation (A : Square ℂ m) : Square ℂ m := Matrix.of fun i j ↦ A i j - 1

def path (A : Square ℂ m) (t : ℝ) : Square ℂ m :=
  Matrix.of fun i j ↦ (t : ℂ) * (A i j - 1) + 1

private theorem path_regular {A : Square ℂ m} (ha : Regular A 3) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Regular (path A t) 3 ∧ ∀ i j, ‖path A t i j - 1‖ ≤ ‖deviation A i j‖ := by
  have hd (i j) : ‖path A t i j - 1‖ ≤ ‖A i j - 1‖ := by
    rw [path, of_apply, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine ⟨⟨⟨fun i ↦ (sum_le_sum fun j _ ↦ hd i j).trans (ha.budget.rows i),
    fun j ↦ (sum_le_sum fun i _ ↦ hd i j).trans (ha.budget.cols j)⟩,
    ⟨fun i j ↦ (hd i j).trans (ha.residual.near i j), ?_, ?_⟩⟩, hd⟩
  · intro i
    simp only [path, of_apply, add_sub_cancel_right, ← mul_sum,
      norm_le_zero_iff.mp (ha.residual.rows i), mul_zero, norm_zero, le_refl]
  · intro j
    simp only [path, of_apply, add_sub_cancel_right, ← mul_sum,
      norm_le_zero_iff.mp (ha.residual.cols j), mul_zero, norm_zero, le_refl]

theorem permanent_bound {A : Square ℂ m} (hm : 0 < m) (ha : Regular A 3) :
    ‖A.permanent‖ ≤ (m.factorial : ℝ) *
      Real.exp (75530240 * squares (deviation A) / (m : ℝ) ^ 2) := by
  let f (t) := (path A t).permanent
  let g (t) := f t * response (path A t) (deviation A)
  let K := 75530240 * squares (deviation A) / (m : ℝ) ^ 2
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (g t) t := by
    apply permanent_derivative (A := path A) _ (path_regular ha ht).1.nonzero
    intro i j
    simpa [path, deviation] using
      (((hasDerivAt_id' t).ofReal_comp.mul_const (A i j - 1)).add_const 1)
  have hb (t) (ht : t ∈ Ico (0 : ℝ) 1) : ‖g t‖ ≤ K * ‖f t‖ + 0 := by
    obtain ⟨hr, he⟩ := path_regular ha (Ico_subset_Icc_self ht)
    have hs (j) : ∑ i, deviation A i j = 0 := norm_le_zero_iff.mp (ha.residual.cols j)
    unfold g
    rw [norm_mul, mul_comm, add_zero]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2), mul_comm]
    exact variation_bound hm hr he hs
  have h0 : ‖f 0‖ ≤ (m.factorial : ℝ) := by
    simp [f, path, Matrix.permanent, Fintype.card_perm]
  have h1 : path A 1 = A := by ext i j; simp [path]
  have ht := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) h0 hb 1
    (right_mem_Icc.mpr zero_le_one)
  simpa only [gronwallBound_ε0, sub_zero, mul_one, f, h1] using ht

end
end
end Sudoku.Mean
