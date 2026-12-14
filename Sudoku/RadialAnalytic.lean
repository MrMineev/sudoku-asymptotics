module

public import Sudoku.RadialBound
import Mathlib.Tactic.Linarith

/-! # Holomorphy of the cumulants on the radial disc -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Metric AnalyticWeights
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem logRatio_curve (hm : 0 < m) {z : ℂ → Cell m → ℂ} {a : ℂ}
    (ha : z a ∈ logDisc m) (hd : ∀ e, DifferentiableAt ℂ (fun b ↦ z b e) a) :
    DifferentiableAt ℂ (fun b ↦ logRatio (z b)) a := by
  have hc : ContinuousAt z a := continuousAt_pi.mpr fun e ↦ (hd e).continuousAt
  have hn := (div_ne_zero_iff.mp (disc_poleFree hm ha).ratio_ne).2
  have hf : DifferentiableAt ℂ (fun b ↦ comparisonRatio (z b)) a := by
    apply DifferentiableAt.div (c := fun b ↦ ((permMatrix (z b)).permanent / m.factorial) ^
      (m ^ 2)) (d := fun b ↦ blockAverage (z b)) _ _ hn
    · apply DifferentiableAt.pow
      apply DifferentiableAt.div_const
      apply DifferentiableAt.fun_sum
      intro σ _
      apply DifferentiableAt.fun_finsetProd
      exact fun i _ ↦ hd (i,σ i)
    apply DifferentiableAt.div_const
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.fun_finsetProd
    exact fun i _ ↦ hd (i.1,(σ i).1)
  exact (branch_deriv (((logRatio_cont hm).continuousAt (isOpen_ball.mem_nhds ha)).comp hc)
    ((hc.eventually (isOpen_ball.eventually_mem ha)).mono fun _ hs ↦ exp_logRatio hm hs)
    hf.hasDerivAt).differentiableAt

theorem radialWith_analytic {p : Fin (m^4) → ℂ} {r : ℝ} (hm : 0 < m)
    (h : LocalLaw (points m) p 1 r) {a : ℂ} (ha : ‖a‖ * r ≤ 1/10^7) :
    DifferentiableAt ℂ (radialWith m p) a := by
  have h' := h.dilate (by norm_num : (0:ℝ) < 1/10^7) ha
  have hd (n : ℕ) : DifferentiableAt ℂ (fun b ↦ AnalyticWeights.moment (dilate (points m) b) p
      (logRatio (m := m)) univ 1 n) a := by
    unfold AnalyticWeights.moment partialAvg
    apply DifferentiableAt.fun_sum
    intro k _
    by_cases hk : (∏ i, p (k i)) = 0
    · simp only [hk,zero_mul]
      exact differentiableAt_const _
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.pow
    apply logRatio_curve hm
    · apply in_logDisc.mpr
      intro e
      simp only [fixCells,mem_univ,ite_true]
      exact h'.mem fun he ↦ hk (prod_eq_zero (mem_univ e) he)
    intro e
    simp only [fixCells,mem_univ,ite_true,dilate]
    exact (differentiableAt_id.mul_const _).const_add _
  exact ((hd 1).add (((hd 2).sub ((hd 1).pow 2)).div_const _)).add
    ((((hd 3).sub (((hd 1).const_mul _).mul (hd 2))).add
      (((hd 1).pow 3).const_mul _)).div_const _)

theorem radial_analytic (hm : 0 < m) (h : LocalLaw (points m) (weights m) 1 (radius m))
    {a : ℂ} (ha : ‖a‖ * radius m ≤ 1/10^7) : DifferentiableAt ℂ (radial m) a :=
  radialWith_analytic hm h ha

end
end
end Sudoku.Mesh
