module

public import Sudoku.LogRatio
public import Sudoku.CumulantBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the scaled permanent derivative to the three-cumulant approximation -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Function Metric Filter AnalyticWeights
open scoped Classical Topology
noncomputable section
variable {m : ℕ} {r : ℝ} {z y : Cell m → ℂ}

theorem logRatio_deriv (hm : 0 < m) {t : ℝ} (ht : interpolate y z t ∈ logDisc m) :
    HasDerivAt (fun s ↦ logRatio (interpolate y z s))
      (ratioResponse (interpolate y z t) (z - y)) t := by
  have hc : ContinuousAt (interpolate y z) t :=
    continuousAt_pi.mpr fun e ↦ (interpolate_deriv y z t e).continuousAt
  have hn := disc_poleFree hm ht
  have hd := ratio_deriv (interpolate_deriv y z t) hn.1 hn.2
  have he := branch_deriv (((logRatio_cont hm).continuousAt
    (isOpen_ball.mem_nhds ht)).comp hc)
    ((hc.eventually (isOpen_ball.eventually_mem ht)).mono fun _ hs ↦
      exp_logRatio hm hs) hd
  rw [mul_div_cancel_left₀ _ hn.ratio_ne] at he
  exact he

theorem logRatio_oscillation (hm : 0 < m) (hr : 0 < r) (hs : r ≤ 1/10^7) :
    Oscillation 1 r (10^11*r^2) (logRatio (m := m)) := by
  intro j z y hz hy hj
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : inside 1 r (interpolate y z t) := by
    intro e
    have he := convex_ball (1:ℂ) (64*r) (hz e) (hy e) ht.1 (sub_nonneg.mpr ht.2)
      (show t + (1-t) = 1 by ring)
    rw [show interpolate y z t e = t • z e + (1-t) • y e by
      simp [interpolate,Complex.real_smul]; ring]
    exact he
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :=
    (logRatio_deriv hm (t := t) (y := y) (z := z) (in_logDisc.mpr (fun e ↦
      ball_subset_ball (show 64*r ≤ 64*(1/10^7) by linarith) (hb t ht e)))).hasDerivWithinAt
      (s := Set.Icc 0 1)
  have hu : ∑ e, ‖(z-y) e‖ ≤ 128*r := by
    rw [sum_eq_single_of_mem j (mem_univ _) (fun e _ he ↦ by simp [hj e he]),Pi.sub_apply]
    have h₁ := mem_ball.mp (hz j)
    have h₂ := mem_ball.mp (hy j)
    rw [dist_eq_norm_sub] at h₁ h₂
    apply (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
    rw [norm_sub_rev 1]
    linarith
  have he (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖ratioResponse (interpolate y z t) (z-y)‖ ≤ 10^11*r^2 := by
    apply (near_slope hm (by positivity : 0 ≤ 64*r) (by linarith)
      (fun e ↦ by simpa only [dist_eq_norm_sub] using (mem_ball.mp (hb t ht e)).le)
      (interpolate_deriv y z t)).2.trans
    nlinarith [mul_le_mul_of_nonneg_left hu hr.le]
  have hl := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd he
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [show interpolate y z 1 = z by funext e; simp [interpolate],
    show interpolate y z 0 = y by funext e; simp [interpolate]] using hl

/-- The log approximation is a sum of three cumulants of the actual log ratio. -/
def logPeak (m : ℕ) :=
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((m^4 : ℕ) : ℂ))
  AnalyticWeights.envelope (meshPoint (q := m^4) ζ) (nearLaw ζ m) (logRatio (m := m)) univ 1

def cellDefect (m : ℕ) := 400*(64*(10^11*radius m^2))^4

def peakDefect (m : ℕ) :=
  (penalty m + (1+farCost m))^(m^2) * (1+cellDefect m)^(m^2) - 1

theorem logPeak_error (hm : 1000 ≤ m) (hg : 10^16 ≤ growth m)
    (hl : Real.log m ≤ growth m / 1000000) :
    ‖rawPeak m - Complex.exp (logPeak m)‖ ≤ peakDefect m * ‖Complex.exp (logPeak m)‖ := by
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hp : 0 < growth m := by linarith
  have hr : 0 < radius m := by unfold radius; positivity
  have hs : radius m ≤ 1/10^8 :=
    one_div_le_one_div_of_le (by norm_num) ((show (10:ℝ)^8 ≤ growth m by linarith).trans
      (le_self_pow₀ (by linarith) (by decide : 9 ≠ 0)))
  have hs' : radius m ≤ 1/10^7 := by linarith
  have ht : 64*(10^11*radius m^2) ≤ 1/100 := by
    linarith [pow_le_pow_left₀ hr.le hs 2]
  have hb (z : Cell m → ℂ) (hz : inside 1 (radius m) z) :
      ‖comparisonRatio z - Complex.exp (logRatio z)‖ ≤ 0 * ‖Complex.exp (logRatio z)‖ := by
    rw [exp_logRatio hm' (in_logDisc.mpr (fun e ↦
      ball_subset_ball (show 64*radius m ≤ 64*(1/10^7) by linarith) (hz e)))]
    simp
  have he := oscillation_bound (Complex.isPrimitiveRoot_exp (m^4) (by positivity)) hm
    (Nat.pow_lt_pow_right (by omega) (by decide : 2 < 4)) hg hl
    (logRatio_regular hm' hr hs') (by positivity) ht (logRatio_oscillation hm' hr hs')
    (le_refl 0) hb
  simpa only [budget,zero_add,one_mul,peakDefect,cellDefect,rawPeak,logPeak] using he

end
end
end Sudoku.Mesh
