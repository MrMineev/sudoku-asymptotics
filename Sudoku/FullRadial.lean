module

public import Sudoku.MeshBlend
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restoring all mesh points for every fixed coefficient

First apply a Taylor estimate in the interpolation parameter at fixed radial
parameter. Then apply Cauchy's inequality in the radial parameter.
-/

namespace Sudoku.Mesh
@[expose] public section
open Finset Filter Topology Metric AnalyticWeights
noncomputable section

def fullRadial (m : ℕ) := radialWith m (fullWeights m)

theorem blend_diff (m : ℕ) (a : ℂ) :
    Differentiable ℂ (fun t ↦ radialWith m (blend m t) a) := by
  intro t
  have hd (n : ℕ) : DifferentiableAt ℂ (fun u ↦ AnalyticWeights.moment (dilate (points m) a)
      (blend m u) (logRatio (m := m)) univ 1 n) t := by
    unfold AnalyticWeights.moment partialAvg
    apply DifferentiableAt.fun_sum
    intro k _
    apply DifferentiableAt.mul_const
    apply DifferentiableAt.fun_finsetProd
    exact fun i _ ↦ (differentiableAt_id.mul_const _).const_add _
  exact ((hd 1).add (((hd 2).sub ((hd 1).pow 2)).div_const _)).add
    ((((hd 3).sub (((hd 1).const_mul _).mul (hd 2))).add
      (((hd 1).pow 3).const_mul _)).div_const _)

theorem fullRadial_close : ∀ᶠ m : ℕ in atTop, ∀ a : ℂ, ‖a‖ ≤ 1/10^8 →
    ‖radial m a - fullRadial m a‖ ≤ 2 / (m:ℝ)^2 := by
  filter_upwards [blend_law,eventually_ge_atTop 2] with m h hm a ha
  have hr : 2 ≤ (m:ℝ)^4 := by
    exact (show (2:ℝ) ≤ m by exact_mod_cast hm).trans
      (le_self_pow₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by decide : 4 ≠ 0))
  have hb (t : ℂ) (ht : t ∈ sphere 0 ((m:ℝ)^4)) :
      ‖radialWith m (blend m t) a‖ ≤ (m:ℝ)^2 := by
    rw [mem_sphere,dist_zero_right] at ht
    exact radialWith_bound (by omega) (h t ht.le) (by linarith)
  have he := taylor_error hr (blend_diff m a).differentiableOn hb 1
  simp only [sum_range_one,coeffAtZero,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,
    div_one,blend_zero,blend_one,pow_one] at he
  refine he.trans (le_of_eq ?_)
  have : 0 < m := by omega
  field_simp

theorem fullRadial_coeff (n : ℕ) : Tendsto (fun m : ℕ ↦ (m:ℂ) *
    (coeffAtZero (radial m) n - coeffAtZero (fullRadial m) n)) atTop (𝓝 0) := by
  let R : ℝ := 1/10^8
  have hp : 0 < R := by unfold R; norm_num
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (2 / R^n)
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [fullRadial_close,blend_law,eventually_ge_atTop 1] with m he hl hm
  have hd (t : ℂ) (ht : ‖t‖ ≤ (m:ℝ)^4) :
      DifferentiableOn ℂ (radialWith m (blend m t)) (closedBall 0 R) := by
    intro a ha
    rw [mem_closedBall,dist_zero_right] at ha
    unfold R at ha
    exact (radialWith_analytic hm (hl t ht) (by linarith)).differentiableWithinAt
  have h₁ : DifferentiableOn ℂ (radial m) (closedBall 0 R) := by
    simpa only [blend_one,radial] using hd 1 (by
      rw [norm_one]; exact one_le_pow₀ (by exact_mod_cast hm))
  have h₀ : DifferentiableOn ℂ (fullRadial m) (closedBall 0 R) := by
    simpa only [blend_zero,fullRadial] using hd 0 (by rw [norm_zero]; positivity)
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hp
    ((h₁.sub h₀).diffContOnCl_ball (Set.Subset.refl _))
    (fun a ha ↦ he a (by rw [mem_sphere,dist_zero_right] at ha; exact ha.le))
  have hu : closedBall (0:ℂ) R ∈ 𝓝 0 := closedBall_mem_nhds _ hp
  rw [iteratedDeriv_sub (h₁.analyticAt hu).contDiffAt (h₀.analyticAt hu).contDiffAt] at hb
  rw [coeffAtZero,coeffAtZero,← sub_div,norm_mul,Complex.norm_natCast,norm_div,
    Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity))
    (Nat.cast_nonneg m)).trans (le_of_eq ?_)
  change _ = 2 / R^n * (m:ℝ)⁻¹
  have : 0 < m := hm
  field_simp

def fullSixth (m : ℕ) := ∑ i ∈ range 7, coeffAtZero (fullRadial m) i

theorem sixth_gap : Tendsto (fun m : ℕ ↦ (m:ℂ) * (sixth m - fullSixth m)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range 7) (fun n _ ↦ fullRadial_coeff n)
  simpa only [sixth,fullSixth,← mul_sum, sum_sub_distrib,sum_const_zero] using h

def FullEstimate : Prop :=
  Tendsto (fun m : ℕ ↦ (m:ℂ) * (fullSixth m - Sudoku.exponent m)) atTop (𝓝 0)

theorem sixth_iff_full : SixthEstimate ↔ FullEstimate := by
  unfold SixthEstimate FullEstimate
  constructor
  · intro h
    simpa only [sub_zero,← mul_sub,sub_sub_sub_cancel_left] using h.sub sixth_gap
  intro h
  simpa only [zero_add,← mul_add,sub_add_sub_cancel] using sixth_gap.add h

theorem statement_of_full (hc : FullEstimate) (hg : GraphEstimate) :
    SudokuTarget.Statement := statement_of_sixth (sixth_iff_full.mpr hc) hg

end
end
end Sudoku.Mesh
