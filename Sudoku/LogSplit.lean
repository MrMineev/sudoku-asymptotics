module

public import Sudoku.PermanentJets
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Ring

/-! # Splitting the logarithm as a germ, without a global branch assumption -/

namespace Sudoku.Mesh
@[expose] public section
open Filter Topology Metric Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def smallP (z : Cell m → ℂ) : ℂ := (permMatrix (1 + z)).permanent / m.factorial
def largeP (z : Cell m → ℂ) := blockAverage (1 + z)

@[simp] theorem smallP_zero : smallP (0 : Cell m → ℂ) = 1 := by
  simp [smallP,permMatrix,Matrix.permanent,Fintype.card_perm,Nat.factorial_ne_zero]

@[simp] theorem largeP_zero : largeP (0 : Cell m → ℂ) = 1 := by
  simp [largeP,blockAverage,blockMatrix,Matrix.permanent,Fintype.card_perm,
    show m * m^2 = m^3 by ring,Nat.factorial_ne_zero]

theorem smallP_analytic : AnalyticAt ℂ (smallP (m := m)) 0 := by
  unfold smallP Matrix.permanent
  apply AnalyticAt.fun_div _ analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact analyticAt_fun_sum _ fun σ _ ↦ analyticAt_fun_prod _ fun i _ ↦
    analyticAt_const.fun_add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) (i,σ i)).analyticAt 0)

theorem largeP_analytic : AnalyticAt ℂ (largeP (m := m)) 0 := by
  unfold largeP blockAverage Matrix.permanent
  apply AnalyticAt.fun_div _ analyticAt_const (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact analyticAt_fun_sum _ fun σ _ ↦ analyticAt_fun_prod _ fun i _ ↦
    analyticAt_const.fun_add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) (i.1,(σ i).1)).analyticAt 0)

theorem log_split (hm : 0 < m) :
    logPower (m := m) 1 =ᶠ[𝓝 0] fun z ↦
      (m:ℂ)^2 * Complex.log (smallP z) - Complex.log (largeP z) := by
  let D := fun z : Cell m → ℂ ↦ logPower 1 z -
    ((m:ℂ)^2 * Complex.log (smallP z) - Complex.log (largeP z))
  have ha : AnalyticAt ℂ D 0 := (logPower_analytic hm 1).fun_sub
    ((analyticAt_const.fun_mul (smallP_analytic.clog (by simp))).fun_sub
      (largeP_analytic.clog (by simp)))
  have ht : ∀ᶠ z in 𝓝 0, ‖D z‖ < Real.pi :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (by simpa [D,logPower,logRatio_one]
      using Real.pi_pos))
  have hs : ∀ᶠ z : Cell m → ℂ in 𝓝 0, 1 + z ∈ logDisc m :=
    (continuousAt_const.add continuousAt_id).eventually
      (isOpen_ball.mem_nhds (by simp [id,Metric.mem_ball]))
  filter_upwards [ht,hs,smallP_analytic.continuousAt.eventually_ne
    (show smallP (0 : Cell m → ℂ) ≠ 0 by simp),largeP_analytic.continuousAt.eventually_ne
    (show largeP (0 : Cell m → ℂ) ≠ 0 by simp)] with z hz hs hp hq
  have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
  have he : Complex.exp (D z) = 1 := by
    rw [show D z = logRatio (1 + z) -
      (↑(m^2 : ℕ) * Complex.log (smallP z) - Complex.log (largeP z)) by
        simp [D,logPower],Complex.exp_sub,exp_logRatio hm hs,Complex.exp_sub,
      Complex.exp_nat_mul,Complex.exp_log hp,Complex.exp_log hq]
    exact div_self (div_ne_zero (pow_ne_zero _ hp) hq)
  apply sub_eq_zero.mp
  change D z = 0
  rw [← Complex.log_exp hi.1 hi.2.le,he,Complex.log_one]

end
end
end Sudoku.Mesh
