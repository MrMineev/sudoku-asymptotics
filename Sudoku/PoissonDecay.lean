module

public import Sudoku.CellMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Decay of the exact finite Poisson weight on the unit circle -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Real
noncomputable section
variable {m : ℕ} {w : ℂ}

theorem poisson_series (m : ℕ) (w : ℂ) :
    poissonWeight m w = (m.factorial : ℂ) / (m : ℂ)^m *
      (∑ j ∈ range (m^2+1), ((m : ℂ) * w)^j / j.factorial) / w^m := by
  rw [poissonWeight, ← Fin.sum_univ_eq_sum_range, mul_sum, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [coefficient, mul_pow]
  ring

theorem poisson_remainder (hm : 10 ≤ m) (hw : ‖w‖ = 1) :
    ‖Complex.exp ((m : ℂ) * w) -
      ∑ j ∈ range (m^2+1), ((m : ℂ) * w)^j / j.factorial‖ ≤ exp (-2*m) := by
  have hr : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have he : ‖(m : ℂ) * w‖ = m := by rw [norm_mul, hw, mul_one, Complex.norm_natCast]
  apply (Complex.exp_bound' ?_).trans
  · rw [he]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (4 : ℝ)^(m^2+1))
    rw [← mul_assoc, ← mul_div_assoc, ← mul_pow]
    apply (mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp _ (by positivity) _)
      (by norm_num : (0 : ℝ) ≤ 2)).trans
    have h : exp ((m^2+1 : ℕ) : ℝ) ≤ (4 : ℝ)^(m^2+1) := by
      rw [← mul_one ((m^2+1 : ℕ) : ℝ), exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    apply le_trans _ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
    rw [← exp_add]
    apply le_trans (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by
      linarith [add_one_le_exp 1]) (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    push_cast
    nlinarith
  · rw [he, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith

theorem poisson_decay (hm : 10 ≤ m) (hw : ‖w‖ = 1) :
    ‖poissonWeight m w‖ ≤ exp (1 / m) / mass m * kernel m w := by
  have hm' : 0 < m := by omega
  have hr : (1 : ℝ) ≤ m := by exact_mod_cast hm'
  have hl : -(1 : ℝ) ≤ w.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have he : ‖Complex.exp ((m : ℂ) * w)‖ = exp (m * w.re) := by
    simp [Complex.norm_exp]
  have ht : exp (-2*m) ≤ (1 / m) * exp (m * w.re) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show (m : ℝ) ≤ exp m by linarith [add_one_le_exp m]) (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    nlinarith
  rw [poisson_series, norm_div, norm_pow, hw, one_pow, div_one, norm_mul, norm_div,
    norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _
    (Complex.exp ((m : ℂ) * w))) (by positivity))
  rw [norm_sub_rev, he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_left ((poisson_remainder hm hw).trans ht) _) (by positivity))
  rw [← add_one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le) (by positivity))
  unfold mass kernel
  rw [div_pow, ← exp_nat_mul, mul_one,
    show -(m : ℝ) * (1 - w.re) = m * w.re - m by ring, exp_sub]
  exact le_of_eq (by field_simp)

end
end
end Sudoku.Mesh
