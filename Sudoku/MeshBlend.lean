module

public import Sudoku.RadialTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interpolation between the full mesh and the near mesh -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Filter Topology AnalyticWeights
noncomputable section

def fullWeights (m : ℕ) := cellWeight (q := m^4) (root m) m

def blend (m : ℕ) (t : ℂ) (i : Fin (m^4)) :=
  fullWeights m i + t * (weights m i - fullWeights m i)

theorem blend_zero (m : ℕ) : blend m 0 = fullWeights m := by ext; simp [blend]
theorem blend_one (m : ℕ) : blend m 1 = weights m := by ext; simp [blend]

theorem farCost_small (n : ℕ) :
    Tendsto (fun m : ℕ ↦ (m:ℝ)^n * farCost m) atTop (𝓝 0) := by
  have ht : Tendsto growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (.of_forall fun m ↦ by unfold farCost; positivity) ?_
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (20*n)).comp ht)
  filter_upwards [ht.eventually (eventually_ge_atTop 4)] with m hm
  rw [Function.comp_apply,farCost,← growth_pow m,← pow_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

theorem variation_gap : ∀ᶠ m in atTop,
    ∑ i, ‖weights m i - fullWeights m i‖ ≤ 5 * farCost m := by
  filter_upwards [growth_large,eventual_law,eventually_ge_atTop 1000] with m hg h hm
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hz : IsPrimitiveRoot (root m) (m^4) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hq := Nat.pow_lt_pow_right (show 1 < m by omega) (by decide : 2 < 4)
  let M := nearMass (root m) (m^4) m
  have hn : M ≠ 0 := by
    intro he
    have hs := h.mass
    simp [weights,nearLaw,show nearMass (root m) (m^4) m = 0 from he] at hs
  have hi (i : Fin (m^4)) : ‖weights m i - fullWeights m i‖ ≤
      ‖weights m i‖ * farCost m + ‖fullWeights m i - nearWeight (root m) m i‖ := by
    have he : weights m i - nearWeight (root m) m i = weights m i * (1 - M) := by
      rw [mul_sub,mul_one,show weights m i * M = nearWeight (root m) m i from
        div_mul_cancel₀ _ hn]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (nearWeight (root m) m i) _).trans
    rw [he,norm_mul,norm_sub_rev (nearWeight _ _ _)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (near_mass hz (by omega) hq hg.1 hg.2)
      (norm_nonneg _)) _
  apply (sum_le_sum fun i _ ↦ hi i).trans
  rw [sum_add_distrib,← sum_mul]
  have he : ∑ i, ‖fullWeights m i - nearWeight (root m) m i‖ ≤ farCost m :=
    far_variation hz (by omega) hg.1 hg.2
  linarith [mul_le_mul_of_nonneg_right h.variation (show 0 ≤ farCost m by
    unfold farCost; positivity)]

theorem blend_law : ∀ᶠ m : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ (m:ℝ)^4 →
    LocalLaw (points m) (blend m t) 1 2 := by
  filter_upwards [variation_gap,eventual_law,eventually_ge_atTop 1000,
    (farCost_small 4).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/5))]
    with m he h hm hf t ht
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hz : IsPrimitiveRoot (root m) (m^4) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hq := Nat.pow_lt_pow_right (show 1 < m by omega) (by decide : 2 < 4)
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro i _
    rw [dist_eq_norm_sub]
    apply (norm_sub_le _ _).trans
    simp [points,meshPoint,hz.norm'_eq_one (NeZero.ne (m^4))]
    norm_num
  · have hs : ∑ i, fullWeights m i = 1 := by
      simpa [fullWeights,cellWeight,meshPoint,← sum_div,moment,cellAverage] using
        moment_zero hm' hz hq
    simp only [blend,sum_add_distrib,← mul_sum,sum_sub_distrib,hs,h.mass,sub_self,mul_zero,add_zero]
  have hs : ∑ i, ‖fullWeights m i‖ ≤ 2 := cell_variation hz hm (by nlinarith)
  unfold blend
  apply (sum_le_sum fun i _ ↦ norm_add_le _ _).trans
  simp only [norm_mul,sum_add_distrib,← mul_sum]
  linarith [mul_le_mul ht he (by positivity) (by positivity)]

end
end
end Sudoku.Mesh
