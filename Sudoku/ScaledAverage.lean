module

public import Sudoku.GradientIntegral
public import Sudoku.StableAverage
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stability on rescaled dummy discs -/

namespace Sudoku.Rect
@[expose] public section
open Metric Real AnalyticWeights Function
open scoped Classical
noncomputable section
variable {m : ℕ} {F : (Fin m → ℂ) → ℂ} {C R r : ℝ} {a : ℂ}

def expandRow (a : ℂ) (v : Fin m → ℂ) (i : Fin m) := 1 + a*(v i-1)

theorem GradientBound.stable (h : GradientBound F C R) (hr : 0 < r)
    (ha : ‖a‖*(64*r) < R) (hb : C*(‖a‖*(64*r))^2 ≤ 1/64) :
    AnalyticWeights.Stable 1 r (fun z ↦ F (expandRow a z)) := by
  let L := ‖a‖*(64*r)
  have hl : 0 ≤ L := by unfold L; positivity
  have he (z : Fin m → ℂ) (hz : inside 1 r z) (i) : ‖expandRow a z i-1‖ ≤ L := by
    rw [expandRow,add_sub_cancel_left,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [dist_eq_norm_sub] using (mem_ball.mp (hz i)).le
  have hd (z : Fin m → ℂ) (hz : inside 1 r z) : expandRow a z ∈ ball 1 R := by
    rw [mem_ball,dist_eq_norm_sub]
    exact ((pi_norm_le_iff_of_nonneg hl).mpr (he z hz)).trans_lt ha
  refine ⟨?_,fun z hz ↦ h.nz _ (hd z hz),?_⟩
  · intro z hz j w hw
    let _ : DecidableEq (Fin m) := fun i j ↦ Classical.propDecidable (i = j)
    have hu : DifferentiableAt ℂ (fun t ↦ expandRow a (update z j t)) w := by
      apply differentiableAt_pi.mpr
      intro i
      by_cases hi : i = j
      · simp only [expandRow,hi,update_self]
        fun_prop
      · simp only [expandRow,update_of_ne hi]
        exact differentiableAt_const _
    exact ((h.diff _ (hd _ (hz.update_mem hw))).comp w hu).differentiableWithinAt
  · intro j z y hz hy hj
    let D := ‖expandRow a z j - expandRow a y j‖
    have hu : D ≤ 2*L := by
      have ht := norm_sub_le_norm_sub_add_norm_sub (expandRow a z j) 1 (expandRow a y j)
      rw [norm_sub_rev 1] at ht
      exact ht.trans (by linarith [he z hz j,he y hy j])
    have ht : C*L*D ≤ 1/32 :=
      (mul_le_mul_of_nonneg_left hu (mul_nonneg h.nonneg hl)).trans (by
        change C * L^2 ≤ 1/64 at hb
        linarith)
    have hx : exp (C*L*D) ≤ 3 := (exp_le_exp.mpr (by linarith)).trans exp_one_lt_three.le
    apply (h.step hl ha (he y hy) (he z hz) j
      (fun i hi ↦ by simp [expandRow,hj i hi])).2.trans
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul ht hx (exp_pos _).le (by norm_num))
      (norm_nonneg _)).trans
    linarith [norm_nonneg (F (expandRow a y))]

end
end
end Sudoku.Rect
