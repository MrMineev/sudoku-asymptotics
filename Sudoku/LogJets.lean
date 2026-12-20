module

public import Sudoku.RepeatedCells
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Mixed jets of powers of the normalized logarithm -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Filter Topology Metric AnalyticWeights
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem logRatio_analytic (hm : 0 < m) : AnalyticAt ℂ (logRatio (m := m)) 1 := by
  have h₁ : (1 : Cell m → ℂ) ∈ logDisc m := mem_ball_self (by norm_num)
  have hn := (div_ne_zero_iff.mp (disc_poleFree hm h₁).ratio_ne).2
  have hp (e : Cell m) : AnalyticAt ℂ (fun z : Cell m → ℂ ↦ z e) 1 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) e).analyticAt 1
  have ha : AnalyticAt ℂ (comparisonRatio (m := m)) 1 := by
    unfold comparisonRatio blockAverage Matrix.permanent
    apply AnalyticAt.fun_div _ _ hn
    · apply AnalyticAt.fun_pow
      apply AnalyticAt.fun_div _ analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact analyticAt_fun_sum _ fun σ _ ↦ analyticAt_fun_prod _ fun i _ ↦ hp (i,σ i)
    apply AnalyticAt.fun_div _ analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    exact analyticAt_fun_sum _ fun σ _ ↦ analyticAt_fun_prod _ fun i _ ↦ hp (i.1,(σ i).1)
  apply (ha.clog (by rw [ratio_one]; simp)).congr
  have hc := (logRatio_cont hm).continuousAt (isOpen_ball.mem_nhds h₁)
  have ht : ∀ᶠ z : Cell m → ℂ in 𝓝 1, ‖logRatio z‖ < Real.pi :=
    hc.norm.eventually (gt_mem_nhds (by simpa [logRatio_one] using Real.pi_pos))
  filter_upwards [ht,isOpen_ball.mem_nhds h₁] with z hz hs
  have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
  rw [← exp_logRatio hm hs,Complex.log_exp hi.1 hi.2.le]

def logPower (r : ℕ) (v : Cell m → ℂ) := logRatio (1 + v) ^ r

theorem logPower_analytic (hm : 0 < m) (r : ℕ) : AnalyticAt ℂ (logPower (m := m) r) 0 := by
  have ha : AnalyticAt ℂ (logRatio (m := m)) (1 + 0) := by
    rw [add_zero]; exact logRatio_analytic hm
  exact (ha.comp (analyticAt_const.fun_add analyticAt_id)).fun_pow r

def rawMoment (m r : ℕ) := radialMean (logPower (m := m) r)

theorem rawMoment_smooth (hm : 0 < m) (r n : ℕ) : ContDiffAt ℂ n (rawMoment m r) 0 := by
  unfold rawMoment radialMean
  apply ContDiffAt.sum
  exact fun k _ ↦ contDiffAt_const.mul (ray_smooth (logPower_analytic hm r) (displacement k) n)

theorem fullRadial_moments (m : ℕ) (a : ℂ) : fullRadial m a =
    cumulants (rawMoment m 1 a) (rawMoment m 2 a) (rawMoment m 3 a) := by
  have he (r : ℕ) : AnalyticWeights.moment (dilate (points m) a) (fullWeights m)
      (logRatio (m := m)) univ 1 r = rawMoment m r a := by
    unfold AnalyticWeights.moment partialAvg rawMoment radialMean logPower likelihood
    refine sum_congr (by ext; simp) ?_
    intro k _
    rw [show fixCells (dilate (points m) a) univ k 1 = 1 + a • displacement k by
      funext i; simp [fixCells,dilate,displacement]]
  unfold fullRadial radialWith AnalyticWeights.envelope
  simp only [he]

def sparseJet (m r n : ℕ) :=
  ∑ t : Fin n → Cell m with repeated t, tupleWeight t * mixedJet (logPower r) t

theorem rawMoment_deriv (hm : 2 ≤ m) (r n : ℕ) :
    iteratedDeriv n (rawMoment m r) 0 = sparseJet m r n :=
  mean_repeated (logPower_analytic (by omega) r) hm n

theorem three_cells {n : ℕ} (hn : n ≤ 6) (t : Fin n → Cell m) (ht : repeated t) :
    (univ.image t).card ≤ 3 := by
  have := support_le t ht
  omega

end
end
end Sudoku.Mesh
