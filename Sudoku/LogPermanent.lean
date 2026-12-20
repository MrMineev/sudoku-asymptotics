module

public import Sudoku.Segment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # A dimension-independent quadratic estimate for the continued logarithm

Integrate the logarithmic derivative, rather than using a principal branch.
The exponential identity holds on the entire segment.
-/

namespace Sudoku
@[expose] public section
open Set MeasureTheory
noncomputable section
variable {m : ℕ} {E : Square ℂ m}

def logPer (E : Square ℂ m) (t : ℝ) : ℂ := ∫ u in (0 : ℝ)..t, slope E u

theorem logPer_zero (E : Square ℂ m) : logPer E 0 = 0 := by simp [logPer]

theorem logPer_deriv (h : Perturbation E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (logPer E) (slope E t) t := by
  have hc : ContinuousOn (slope E) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    intro x hx
    exact (slope_continuousAt E (h.nonzero ⟨hx.1, hx.2.trans ht.2⟩)).continuousWithinAt
  have ho : IsOpen {x | per E x ≠ 0} := isOpen_ne_fun (per_continuous E) continuous_const
  exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter ho (fun _ hx ↦ slope_continuousAt E hx) t
      (h.nonzero ht)) (slope_continuousAt E (h.nonzero ht))

theorem per_eq_exp (h : Perturbation E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    per E t = m.factorial * Complex.exp (logPer E t) := by
  let f (x : ℝ) := per E x * Complex.exp (-logPer E x)
  have hd (x : ℝ) (hx : x ∈ uIcc 0 t) : HasDerivAt f 0 x := by
    rw [uIcc_of_le ht.1] at hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans ht.2⟩
    apply ((per_deriv E x).fun_mul (logPer_deriv h hx').neg.cexp).congr_deriv
    have he : per E x * slope E x = tangent E x := by
      rw [slope_eq, mul_div_cancel₀ _ (h.nonzero hx')]
    rw [← he]
    ring
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ ↦ 0) hd
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at hc
  simp only [f, logPer_zero, per_zero, Complex.exp_zero, div_one,
    Complex.exp_neg, ← div_eq_mul_inv] at hc
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp hc

/-- `energy E` is the squared Frobenius norm. -/
theorem logPer_bound (h : Perturbation E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (m : ℝ) ^ 2 * ‖logPer E t‖ ≤ 16 * energy E * t := by
  by_cases hm : m = 0
  · subst m
    simp [energy]
  have hp : 0 < (m : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) _
  have hu : ‖logPer E t‖ ≤ 16 * energy E / (m : ℝ) ^ 2 * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le ht.1] at hx
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact h.slope_bound ⟨hx.1.le, hx.2.trans ht.2⟩
  rw [sub_zero, abs_of_nonneg ht.1] at hu
  apply (mul_le_mul_of_nonneg_left hu hp.le).trans
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']

theorem permanent_log_bound (h : Perturbation E) :
    ∃ g : ℝ → ℂ, g 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (slope E t) t ∧
        per E t ≠ 0 ∧ per E t = m.factorial * Complex.exp (g t)) ∧
      (m : ℝ) ^ 2 * ‖g 1‖ ≤ 16 * energy E := by
  refine ⟨logPer E, logPer_zero E, fun _ ht ↦
    ⟨logPer_deriv h ht, h.nonzero ht, per_eq_exp h ht⟩, ?_⟩
  simpa using logPer_bound h (right_mem_Icc.mpr zero_le_one)

end
end
end Sudoku
