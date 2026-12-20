module

public import Sudoku.TotalBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The full outer Fourier error, without geometric hypotheses -/

namespace Sudoku.Mesh
@[expose] public section
open Real Filter Finset
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

private theorem overhead (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≤ m,
      -(m : ℝ)^2 * gain / 2 + allowance B (m^4) n ≤ -(m : ℝ) * growth m / 256 := by
  have hg := gain_pos
  have ht : Tendsto (fun m : ℕ ↦ (m : ℝ) * gain) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hg
  have hu : Tendsto growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  filter_upwards [growth_large, hu.eventually (eventually_ge_atTop (1/gain)),
    ht.eventually (eventually_ge_atTop (4*B)), eventually_ge_atTop 1] with m h hl hm hm' n hn
  change 4*B ≤ (m : ℝ) * gain at hm
  have hp : (1 : ℝ) ≤ m := by exact_mod_cast hm'
  have h₁ : growth m ≤ (m : ℝ) * gain := by
    have he : growth m ^ 2 ≤ m := by
      rw [← growth_pow m]
      exact pow_le_pow_right₀ (by linarith [h.1]) (by decide)
    rw [div_le_iff₀ hg] at hl
    linarith [mul_le_mul_of_nonneg_left hl (by linarith [h.1] : 0 ≤ growth m),
      mul_le_mul_of_nonneg_right he hg.le]
  have h₂ : B + 2 * log ((m^4 : ℕ) : ℝ) ≤ (m : ℝ) * gain / 3 := by
    rw [Nat.cast_pow,log_pow]; norm_num; linarith [h.2, h.1]
  have h₃ := mul_le_mul h₂ (Nat.cast_le.mpr hn) (Nat.cast_nonneg (α := ℝ) n)
    (by positivity)
  unfold allowance
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (sq_nonneg (m : ℝ)) hg.le]

theorem exterior_bound : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    exterior ζ (m^4) m tolerance ≤ mass m ^ (m^2) * exp (-(m : ℝ) * growth m / 256) := by
  obtain ⟨B,_,ht⟩ := total_bound
  filter_upwards [deletion_cost, overhead B, eventually_ge_atTop 4] with m hc ho hm ζ hz
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  have hn : 0 < n := by omega
  let _ : NeZero (n+2) := ⟨by omega⟩
  have hq : 16*n^2 ≤ (n+2)^4 := by
    rw [show (n+2)^4 = (n+2)^2 * (n+2)^2 by ring]
    exact Nat.mul_le_mul (by nlinarith) (by nlinarith)
  apply (exterior_induct hz n (hc n rfl) (ht _ _ hn hq _ hz)).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (ho n (by omega)))
    (pow_nonneg (mass_pos (by omega)).le _)

theorem remaining_le (ζ : ℂ) (q : ℕ) (R : Set (Cell m → ℂ)) :
    ‖remaining ζ q R tolerance‖ ≤
      (m.factorial : ℝ) ^ (m^2) * exterior ζ q m tolerance := by
  have he (z : Cell m → ℂ) : ‖(R ∪ {w | Close w tolerance})ᶜ.indicator integrand z‖ ≤
      {w | ¬Close w tolerance}.indicator (fun w ↦ ‖integrand w‖) z := by
    by_cases h : z ∈ R <;> by_cases hc : Close z tolerance <;> simp [h,hc]
  rw [remaining, regionTail, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, exterior, average, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ he _)

theorem outer_tail : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    ‖(skeletonCount m : ℂ) -
      (skeletonMain m : ℂ) * tableAverage ζ (m^4) ((comparisonSet m).indicator comparisonRatio)‖ ≤
      skeletonMain m * exp (-(m : ℝ) * growth m / 512) := by
  filter_upwards [cutoff_error, exterior_bound, growth_large, eventually_ge_atTop 3]
    with m hc he hg hm ζ hz
  have hr : ‖remaining ζ (m^4) (comparisonSet m) tolerance‖ ≤
      skeletonMain m * exp (-(m : ℝ) * growth m / 256) := by
    apply (remaining_le _ _ _).trans
    apply (mul_le_mul_of_nonneg_left (he ζ hz) (by positivity :
      0 ≤ (m.factorial : ℝ)^(m^2))).trans
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (mass_skeleton hm) (exp_pos _).le
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add (hc ζ hz) hr).trans
  rw [← mul_add, ← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by unfold skeletonMain; positivity)
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
  apply le_trans _ (add_one_le_exp _)
  have h : (3 : ℝ) ≤ m := by exact_mod_cast hm
  linarith [mul_le_mul hg.1 h (by norm_num) (by linarith [hg.1])]

end
end
end Sudoku.Mesh
