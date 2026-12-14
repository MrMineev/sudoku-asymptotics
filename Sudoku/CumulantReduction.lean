module

public import Sudoku.LogOscillation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction of the band estimate to evaluation of three explicit cumulants -/

namespace Sudoku.Mesh
@[expose] public section
open Real Filter Topology
noncomputable section

private def loss (m : ℕ) :=
  (m:ℝ)^2 * (penalty m + farCost m + cellDefect m)

private theorem loss_small : Tendsto (fun m : ℕ ↦ (m:ℝ) * loss m) atTop (𝓝 0) := by
  have ht : Tendsto growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun m : ℕ ↦ (m:ℝ)^3 * farCost m) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun m ↦ by unfold farCost; positivity) ?_
      ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 60).comp ht)
    filter_upwards [ht.eventually (eventually_ge_atTop 4)] with m hm
    rw [Function.comp_apply,farCost,← growth_pow m,← pow_mul]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)
  have hc : Tendsto (fun m : ℕ ↦ (m:ℝ)^3 * cellDefect m) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop (by decide : (12:ℕ) ≠ 0)).comp ht).inv_tendsto_atTop.const_mul
      (400*(64*(10:ℝ)^11)^4)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hm
    change 400*(64*(10:ℝ)^11)^4 * (growth m ^ 12)⁻¹ = _
    rw [cellDefect,radius,← growth_pow m]
    field_simp
  have h := ((hf.const_mul (exp 4718592)).add hf).add hc
  simp only [mul_zero,add_zero] at h
  apply h.congr
  intro m
  unfold loss penalty
  ring

private theorem unscale {f : ℕ → ℝ} (h : Tendsto (fun m : ℕ ↦ (m:ℝ) * f m) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have ht := h.mul (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  change (m:ℝ) * f m * (m:ℝ)⁻¹ = _
  field_simp

theorem defect_small : Tendsto (fun m : ℕ ↦ (m:ℝ) * peakDefect m) atTop (𝓝 0) := by
  have hl (m) : 0 ≤ loss m := by
    unfold loss penalty farCost cellDefect
    positivity
  have ht := loss_small.const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards with m
    apply mul_nonneg (Nat.cast_nonneg m)
    unfold peakDefect
    apply sub_nonneg.mpr
    have hp : 0 ≤ penalty m := by unfold penalty farCost; positivity
    have hf : 0 ≤ farCost m := by unfold farCost; positivity
    have hc : 0 ≤ cellDefect m := by unfold cellDefect; positivity
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  filter_upwards [(unscale loss_small).eventually (gt_mem_nhds zero_lt_one)] with m hm
  have he : peakDefect m ≤ exp (loss m) - 1 := by
    unfold peakDefect loss
    rw [mul_add,exp_add,← Nat.cast_pow,exp_nat_mul,exp_nat_mul]
    apply sub_le_sub _ le_rfl
    apply mul_le_mul _ _ (by unfold cellDefect; positivity) (by positivity)
    · apply pow_le_pow_left₀ (by unfold penalty farCost; positivity)
      linarith [add_one_le_exp (penalty m + farCost m)]
    apply pow_le_pow_left₀ (by unfold cellDefect; positivity)
    linarith [add_one_le_exp (cellDefect m)]
  have hb := abs_exp_sub_one_le (show |loss m| ≤ 1 by rw [abs_of_nonneg (hl m)]; exact hm.le)
  rw [abs_of_nonneg (hl m)] at hb
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (he.trans ((le_abs_self _).trans hb)) (Nat.cast_nonneg m)

theorem raw_cumulants : Tendsto (fun m : ℕ ↦ (m:ℂ) *
    (rawPeak m / Complex.exp (logPeak m) - 1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ defect_small
  filter_upwards [growth_large,eventually_ge_atTop 1000] with m hg hm
  rw [norm_mul,Complex.norm_natCast,div_sub_one (Complex.exp_ne_zero _),norm_div]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (norm_pos_iff.mpr
    (Complex.exp_ne_zero _))).mpr (logPeak_error hm hg.1 hg.2)) (Nat.cast_nonneg m)

theorem normalized_raw_error : Tendsto (fun m : ℕ ↦ (m:ℂ) *
    ((peak m - rawPeak m) / exp (Sudoku.exponent m))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hx := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hx
  filter_upwards [raw_error,growth_large,eventually_ge_atTop 1] with m he hg hm
  rw [norm_mul,Complex.norm_natCast,Function.comp_apply,pow_one,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (exp_pos _),← exp_add]
  apply he.trans (exp_le_exp.mpr _)
  have hr : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl : 1/(12*(m:ℝ)) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  unfold Sudoku.exponent
  linarith [mul_le_mul_of_nonneg_left hg.1 (Nat.cast_nonneg (α := ℝ) m)]

def CumulantEstimate : Prop :=
  Tendsto (fun m : ℕ ↦ (m:ℂ) * (logPeak m - Sudoku.exponent m)) atTop (𝓝 0)

theorem peak_of_cumulants (hc : CumulantEstimate) : PeakEstimate := by
  let u := fun m ↦ logPeak m - (Sudoku.exponent m : ℂ)
  have ht : Tendsto (fun m : ℕ ↦ (m:ℝ) * ‖u m‖) atTop (𝓝 0) := by
    unfold CumulantEstimate at hc
    simpa only [norm_mul,Complex.norm_natCast] using tendsto_zero_iff_norm_tendsto_zero.mp hc
  have hu : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (unscale ht)
  have hv : Tendsto (fun m : ℕ ↦ (m:ℂ) * (Complex.exp (u m) - 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := ht.const_mul 2
    rw [mul_zero] at hb
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hb
    filter_upwards [(unscale ht).eventually (gt_mem_nhds zero_lt_one)] with m hm
    rw [norm_mul,Complex.norm_natCast,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hm.le) (Nat.cast_nonneg m)
  have h := normalized_raw_error.add ((raw_cumulants.mul hu.cexp).add hv)
  rw [zero_mul,zero_add,zero_add] at h
  apply h.congr
  intro m
  unfold u
  rw [Complex.exp_sub,← Complex.ofReal_exp]
  have h₁ := Complex.exp_ne_zero (logPeak m)
  have h₂ : (exp (Sudoku.exponent m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  field_simp
  ring

theorem statement_of_cumulants (hc : CumulantEstimate) (hg : GraphEstimate) :
    SudokuTarget.Statement := statement_of_peak (peak_of_cumulants hc) hg

end
end
end Sudoku.Mesh
