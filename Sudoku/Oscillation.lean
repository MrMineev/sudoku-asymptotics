module

public import Sudoku.TiltDerivatives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One-cell oscillations bound all three conditional cumulant increments -/

namespace Sudoku.AnalyticWeights
@[expose] public section
open Finset Function Metric
open scoped Classical
noncomputable section

private theorem graded_jet {R : ℝ} (hr : 0 < R) {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F (closedBall 0 R))
    (hb : ∀ a ∈ sphere 0 R, ‖F a‖ ≤ 3) :
    Graded (4/R) (jet F 1) (second (jet F 1) (jet F 2)) (third (jet F 1) (jet F 2) (jet F 3)) := by
  have he (n) : ‖jet F n‖ ≤ (n.factorial : ℝ) * 3 / R^n :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
      (hf.diffContOnCl_ball (Set.Subset.refl _)) hb
  have h₁ := he 1
  have h₂ := he 2
  have h₃ := he 3
  norm_num [Nat.factorial] at h₁ h₂ h₃
  refine ⟨h₁.trans (by gcongr; norm_num),?_,?_⟩
  · unfold second
    rw [norm_div,Complex.norm_ofNat]
    apply (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [norm_pow]
    apply (div_le_div_of_nonneg_right
      (add_le_add h₂ (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)) (by norm_num)).trans
    field_simp
    norm_num
  · unfold third
    rw [norm_div,Complex.norm_ofNat]
    apply (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) (by norm_num : (0:ℝ) ≤ 6)).trans
    simp only [norm_mul,norm_pow,Complex.norm_ofNat]
    apply (div_le_div_of_nonneg_right (add_le_add (add_le_add h₃
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3)) h₂
        (norm_nonneg _) (by positivity)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 3)
        (by norm_num : (0:ℝ) ≤ 2))) (by norm_num)).trans
    field_simp
    norm_num

variable {ι J : Type} [Fintype ι] [Fintype J] {x p : ι → ℂ} {c : ℂ} {r d : ℝ}
  {f : (J → ℂ) → ℂ}

theorem LocalLaw.increments (h : LocalLaw x p c r) (hf : regular c r f)
    (hd : 0 < d) (ho : Oscillation c r d f) : Increments x p c r (64*d) f := by
  intro S j hj z hz w hw
  let F := tiltAvg x p f S (update z j w)
  let H := tiltAvg x p f (insert j S) z
  let R := 1 / (16*d)
  have hr : 0 < R := by unfold R; positivity
  have hs (a : ℂ) (ha : a ∈ closedBall 0 R) :
      Stable c r (fun y ↦ Complex.exp (a * f y)) := by
    apply ho.stable hf
    rw [mem_closedBall,dist_zero_right] at ha
    exact (mul_le_mul_of_nonneg_right ha hd.le).trans_eq (by unfold R; field_simp)
  have hn (a) (ha : a ∈ closedBall 0 R) : H a ≠ 0 :=
    (h.stable_partial (hs a ha) _).nz z hz
  have hF : Differentiable ℂ F := tilt_differentiable _ _ _ _ _
  have hH : Differentiable ℂ H := tilt_differentiable _ _ _ _ _
  have hq := graded_jet hr (hF.differentiableOn.div hH.differentiableOn hn)
    (fun a ha ↦ h.stable_ratio (hs a (sphere_subset_closedBall ha)) hj hz hw)
  obtain ⟨e₁,e₂,e₃⟩ := quotient_cumulants hF hH (h.tilt_zero _ _ _) (h.tilt_zero _ _ _)
  have hjet (T : Finset J) (y : J → ℂ) : moment x p f T y = jet (tiltAvg x p f T y) :=
    funext fun n ↦ (tilt_moment x p f T y n).symm
  have ht : 64*d = 4/R := by unfold R; field_simp; ring
  dsimp only
  rw [hjet,hjet,ht,e₁,e₂,e₃]
  exact hq

end
end
end Sudoku.AnalyticWeights
