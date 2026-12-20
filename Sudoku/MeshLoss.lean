module

public import Sudoku.BandEstimate

/-! # Cost of replacing the oscillatory balance measure by its absolute value -/

namespace Sudoku.Mesh
@[expose] public section
open Filter Real Finset
noncomputable section
variable {m q : ℕ}

theorem count_loss : ∀ᶠ m : ℕ in atTop,
    skeletonMain m ≤ skeletonCount m * exp m := by
  obtain ⟨r,hr,he⟩ := band_estimate
  filter_upwards [he,eventually_ge_atTop 2,hr.eventually
    (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with m h hm h₁
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : -1 ≤ r m := by
    change -1 < (m : ℝ) * r m at h₁
    nlinarith
  have hu : 1 / (12 * (m : ℝ)) ≤ 1 / 12 := by gcongr; linarith
  rw [h,mul_assoc,← exp_add]
  exact le_mul_of_one_le_right (by unfold skeletonMain; positivity)
    (one_le_exp_iff.mpr (by unfold Sudoku.exponent; linarith))

theorem absolute_loss : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    (m.factorial : ℝ)^(m^2) * total ζ (m^4) m ≤
      skeletonCount m * exp (10 * log m * m) := by
  obtain ⟨B,_,ht⟩ := total_bound
  filter_upwards [count_loss,eventually_ge_atTop 4,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (B+1))] with m hc hm hl ζ hz
  change B+1 ≤ log m at hl
  have hq : 16*m^2 ≤ m^4 := by
    rw [show m^4 = m^2 * m^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  apply (mul_le_mul_of_nonneg_left (ht _ _ (by omega) hq ζ hz) (by positivity)).trans
  rw [← mul_assoc,← mul_pow]
  apply (mul_le_mul_of_nonneg_right ((mass_skeleton (by omega : 3 ≤ m)).trans hc)
    (exp_pos _).le).trans
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,allowance,Nat.cast_pow,log_pow]
  norm_num
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ m))
      (Nat.cast_nonneg (α := ℝ) m)]

theorem permanent_average [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (m : ℕ) :
    (∑ k : Cell m → Fin q, ‖(permMatrix (phase ζ k)).permanent‖ ^ (m^2)) /
      (q : ℝ)^(m^2) = (m.factorial : ℝ)^(m^2) * total ζ q m := by
  rw [total,average,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  have hu (e) : ‖phase ζ k e‖ = 1 := by simp [phase,hz.norm'_eq_one (NeZero.ne q)]
  rw [modulus_pow hu,modulus,← mul_pow,mul_div_cancel₀ _ (by positivity)]

end
end
end Sudoku.Mesh
