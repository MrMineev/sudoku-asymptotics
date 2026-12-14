module

public import Sudoku.RadialAnalytic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Only degrees through six of the radial cumulants are needed -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Metric Filter Topology AnalyticWeights
noncomputable section

def coeffAtZero (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / n.factorial

theorem taylor_error {R B : ℝ} (hr : 2 ≤ R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hb : ∀ a ∈ sphere 0 R, ‖f a‖ ≤ B)
    (k : ℕ) : ‖f 1 - ∑ i ∈ range k, coeffAtZero f i‖ ≤ B * R⁻¹ ^ k * 2 := by
  have hp : 0 < R := by linarith
  have hi : R⁻¹ ≤ 1/2 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
  have hs : HasSum (coeffAtZero f) (f 1) := by
    have ht := Complex.hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall)
      (show (1:ℂ) ∈ ball 0 R by simp; linarith)
    simp only [sub_zero,one_pow,one_mul,smul_eq_mul,inv_mul_eq_div] at ht
    exact ht
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (B * R⁻¹ ^ k)
  rw [show (1-(1:ℝ)/2)⁻¹ = 2 by norm_num] at hg
  apply ((hasSum_nat_add_iff' k).mpr hs).norm_le_of_bounded hg
  intro i
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (i+k) hp
    (hf.diffContOnCl_ball (Set.Subset.refl _)) hb
  have hn : 0 < ((i+k).factorial : ℝ) := by positivity
  have hnB : 0 ≤ B := (norm_nonneg _).trans
    (hb (R:ℂ) (by simp [Real.norm_eq_abs,abs_of_pos hp]))
  rw [coeffAtZero,norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right he hn.le).trans ?_
  calc
    _ = B * R⁻¹ ^ k * R⁻¹ ^ i := by rw [pow_add,inv_pow,inv_pow]; field_simp
    _ ≤ _ := by gcongr

theorem eventual_law : ∀ᶠ m in atTop, LocalLaw (points m) (weights m) 1 (radius m) := by
  filter_upwards [growth_large,eventually_ge_atTop 1000] with m hg hm
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  exact near_law (Complex.isPrimitiveRoot_exp (m^4) (by positivity)) hm
    (Nat.pow_lt_pow_right (by omega) (by decide : 2 < 4)) hg.1 hg.2

def sixth (m : ℕ) := ∑ i ∈ range 7, coeffAtZero (radial m) i

theorem radial_tail : Tendsto (fun m : ℕ ↦ (m:ℂ) * (logPeak m - sixth m)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  have hu := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp ht).inv_tendsto_atTop.const_mul
    (2*((10:ℝ)^7)^7)
  rw [mul_zero] at hu
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hu
  filter_upwards [growth_large,eventual_law,eventually_gt_atTop 0] with m hg hl hm
  let R := growth m ^ 9 / 10^7
  have hp : 0 < growth m := by linarith [hg.1]
  have hr : 2 ≤ R := by
    unfold R
    linarith [hg.1, le_self_pow₀ (show 1 ≤ growth m by linarith [hg.1]) (by decide : 9 ≠ 0)]
  have hR (a : ℂ) (ha : a ∈ closedBall 0 R) : ‖a‖ * radius m ≤ 1/10^7 := by
    rw [mem_closedBall,dist_zero_right] at ha
    refine (mul_le_mul_of_nonneg_right ha hl.pos.le).trans ?_
    unfold R radius
    exact le_of_eq (by field_simp)
  have he := taylor_error hr (fun a ha ↦ (radial_analytic hm hl (hR a ha)).differentiableWithinAt)
    (fun a ha ↦ radial_bound hm hl (hR a (sphere_subset_closedBall ha))) 7
  rw [norm_mul,Complex.norm_natCast,← radial_one]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)).trans (le_of_eq ?_)
  change _ = 2*((10:ℝ)^7)^7 * (growth m ^ 3)⁻¹
  unfold R
  rw [← growth_pow m]
  field_simp

def SixthEstimate : Prop :=
  Tendsto (fun m : ℕ ↦ (m:ℂ) * (sixth m - Sudoku.exponent m)) atTop (𝓝 0)

theorem cumulants_iff_sixth : CumulantEstimate ↔ SixthEstimate := by
  unfold CumulantEstimate SixthEstimate
  constructor
  · intro h
    simpa only [sub_zero,← mul_sub,sub_sub_sub_cancel_left] using h.sub radial_tail
  intro h
  simpa only [zero_add,← mul_add,sub_add_sub_cancel] using radial_tail.add h

theorem statement_of_sixth (hc : SixthEstimate) (hg : GraphEstimate) :
    SudokuTarget.Statement := statement_of_cumulants (cumulants_iff_sixth.mpr hc) hg

end
end
end Sudoku.Mesh
