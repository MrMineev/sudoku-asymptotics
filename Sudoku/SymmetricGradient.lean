module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A stationary point for scale-invariant symmetric functions -/

namespace Sudoku.Rect
@[expose] public section
open Finset Metric Filter Topology
noncomputable section
variable {m : ℕ} {F : (Fin m → ℂ) → ℂ}

def axis (j : Fin m) : Fin m → ℂ := Pi.single j 1

theorem line_derivative {v : Fin m → ℂ} (hf : DifferentiableAt ℂ F v) (d : Fin m → ℂ) :
    HasDerivAt (fun t : ℂ ↦ F (v + t • d)) (fderiv ℂ F v d) 0 := by
  have hd : HasDerivAt (fun t : ℂ ↦ v + t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const d).const_add v)
  have hh : HasFDerivAt F (fderiv ℂ F v) (v + (0:ℂ) • d) := by
    simpa using hf.hasFDerivAt
  exact hh.comp_hasDerivAt 0 hd

theorem symmetric_gradient (hf : DifferentiableAt ℂ F 1)
    (hs : ∀ (σ : Equiv.Perm (Fin m)) v, F (v ∘ σ) = F v)
    (hc : ∀ d : ℂ, d ≠ 0 → F (fun _ ↦ d) = F 1) (j : Fin m) :
    fderiv ℂ F 1 (axis j) = 0 := by
  have he (i : Fin m) : fderiv ℂ F 1 (axis i) = fderiv ℂ F 1 (axis j) := by
    let σ := Equiv.swap i j
    have hp (t : ℂ) : (1 + t • axis j) ∘ σ = 1 + t • axis i := by
      funext l
      have hh : σ l = j ↔ l = i := by rw [← σ.eq_symm_apply]; simp [σ]
      simp [axis,Pi.single_apply,hh]
    apply (line_derivative hf (axis i)).unique
    simpa only [← hp,hs] using line_derivative hf (axis j)
  have h₁ : fderiv ℂ F 1 1 = 0 := by
    apply (line_derivative hf 1).unique
    apply (hasDerivAt_const (0:ℂ) (F 1)).congr_of_eventuallyEq
    have hn : ∀ᶠ t : ℂ in 𝓝 0, 1 + t ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by simp)
    filter_upwards [hn] with t ht
    rw [show (1 : Fin m → ℂ) + t • 1 = fun _ ↦ 1+t by ext; simp]
    exact hc _ ht
  have ht := map_sum (fderiv ℂ F 1) axis univ
  simp_rw [he] at ht
  rw [show ∑ i, axis i = (1 : Fin m → ℂ) by ext; simp [axis,Pi.single_apply],
    h₁,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (Nat.cast_ne_zero.mpr (by have := j.isLt; omega))

def logSlope (F : (Fin m → ℂ) → ℂ) (j : Fin m) (v : Fin m → ℂ) :=
  fderiv ℂ F v (axis j) / F v

theorem axis_bound {v : Fin m → ℂ} {R : ℝ} (hr : 0 < R) (hn : F v ≠ 0)
    (j : Fin m) (hf : ∀ t ∈ closedBall (0:ℂ) R, DifferentiableAt ℂ F (v + t • axis j))
    (hb : ∀ t ∈ closedBall (0:ℂ) R, ‖F (v + t • axis j) - F v‖ ≤ ‖F v‖/8) :
    ‖logSlope F j v‖ ≤ 2/R := by
  let G := fun t : ℂ ↦ F (v + t • axis j)
  have hd : DifferentiableOn ℂ G (closedBall 0 R) := by
    intro t ht
    have ha := ((hasDerivAt_id' t).smul_const (axis j)).const_add v
    exact ((hf t ht).comp t ha.differentiableAt).differentiableWithinAt
  have he (t) (ht : t ∈ sphere (0:ℂ) R) : ‖G t‖ ≤ 2 * ‖F v‖ := by
    have hu : ‖G t - F v‖ ≤ ‖F v‖/8 := hb t (sphere_subset_closedBall ht)
    linarith [norm_le_norm_sub_add (G t) (F v),norm_nonneg (F v)]
  have h₀ : DifferentiableAt ℂ F v := by simpa using hf 0 (mem_closedBall_self hr.le)
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball (Set.Subset.refl _)) he
  rw [show deriv G 0 = _ from (line_derivative h₀ (axis j)).deriv] at hh
  rw [logSlope,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),div_mul_eq_mul_div]
  exact hh

theorem slope_schwarz {R C : ℝ} (j : Fin m)
    (hf : ∀ v ∈ ball (1 : Fin m → ℂ) R, AnalyticAt ℂ F v)
    (hn : ∀ v ∈ ball (1 : Fin m → ℂ) R, F v ≠ 0)
    (h₀ : fderiv ℂ F 1 (axis j) = 0)
    (hb : ∀ v ∈ ball (1 : Fin m → ℂ) R, ‖logSlope F j v‖ ≤ C)
    {v : Fin m → ℂ} (hv : v ∈ ball (1 : Fin m → ℂ) R) :
    ‖logSlope F j v‖ ≤ C / R * ‖v-1‖ := by
  let L := ContinuousLinearMap.apply ℂ ℂ (axis j)
  have hd : DifferentiableOn ℂ (logSlope F j) (ball 1 R) := by
    intro w hw
    have he := hf w hw
    exact (((L.analyticAt _).comp he.fderiv).div he (hn w hw)).differentiableAt.differentiableWithinAt
  have he : logSlope F j 1 = 0 := by simp [logSlope,h₀]
  have hm : Set.MapsTo (logSlope F j) (ball 1 R) (closedBall (logSlope F j 1) C) := by
    intro w hw
    rw [mem_closedBall,he,dist_zero_right]
    exact hb w hw
  simpa only [he,dist_zero_right,dist_eq_norm_sub,sub_zero] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hv

end
end
end Sudoku.Rect
