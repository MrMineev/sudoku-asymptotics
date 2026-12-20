module

public import Sudoku.FrozenRatio
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single branch of the log comparison ratio on a fixed polydisc -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Function Metric Filter AnalyticWeights
open scoped Classical Topology
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

theorem branch_deriv {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {F G : 𝕜 → ℂ} {v : ℂ} {a : 𝕜} (hc : ContinuousAt F a)
    (he : ∀ᶠ b in 𝓝 a, Complex.exp (F b) = G b) (hd : HasDerivAt G v a) :
    HasDerivAt F (v / G a) a := by
  have hn : G a ≠ 0 := he.self_of_nhds ▸ Complex.exp_ne_zero _
  have hm : (fun b ↦ G b / G a) a ∈ Complex.slitPlane := by
    simp [div_self hn]
  have hl := ((Complex.hasDerivAt_log hm).comp a (hd.div_const (G a))).add_const (F a)
  simp only [div_self hn,inv_one,one_mul] at hl
  apply hl.congr_of_eventuallyEq
  have ht : ∀ᶠ b in 𝓝 a, ‖F b - F a‖ < Real.pi :=
    (hc.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [he,ht] with b hb hb'
  change F b = Complex.log (G b / G a) + F a
  have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hb')
  rw [← hb,← he.self_of_nhds,← Complex.exp_sub,Complex.log_exp hi.1 hi.2.le,sub_add_cancel]

def logDisc (m : ℕ) := ball (1 : Cell m → ℂ) (64 * (1/10^7))

theorem in_logDisc : z ∈ logDisc m ↔ inside 1 (1/10^7) z :=
  dist_pi_lt_iff (by norm_num : (0:ℝ) < 64 * (1/10^7))

theorem disc_poleFree (hm : 0 < m) (hz : z ∈ logDisc m) : PoleFree z := by
  apply (near_slope (f := fun _ ↦ z) (t := 0) (v := 0) hm
    (by norm_num : (0:ℝ) ≤ 64*(1/10^7)) (by norm_num) _
    (fun e ↦ hasDerivAt_const _ _)).1
  intro e
  simpa only [dist_eq_norm_sub] using (mem_ball.mp (in_logDisc.mp hz e)).le

theorem ratio_one : comparisonRatio (1 : Cell m → ℂ) = 1 := by
  simp [comparisonRatio, permMatrix, blockAverage, blockMatrix, Matrix.permanent,
    Fintype.card_perm, show m * m^2 = m^3 by ring, Nat.factorial_ne_zero]

theorem branch_exists (hm : 0 < m) :
    ∃ f : (Cell m → ℂ) → ℂ, ContinuousOn f (logDisc m) ∧ f 1 = 0 ∧
      ∀ z ∈ logDisc m, Complex.exp (f z) = comparisonRatio z := by
  have h₁ : (1 : Cell m → ℂ) ∈ logDisc m := mem_ball_self (by norm_num)
  have hc : IsSimplyConnected (logDisc m) := by
    let _ : ContractibleSpace (logDisc m) :=
      (convex_ball (1 : Cell m → ℂ) (64*(1/10^7))).contractibleSpace ⟨1,h₁⟩
    exact SimplyConnectedSpace.ofContractible _
  have hd : ContinuousOn comparisonRatio (logDisc m) := by
    apply ContinuousOn.div
    · apply Continuous.continuousOn
      unfold permMatrix Matrix.permanent
      exact ((continuous_finsetSum _ fun σ _ ↦ continuous_finsetProd _ fun j _ ↦
        continuous_apply (j,σ j)).div_const _).pow _
    · apply Continuous.continuousOn
      unfold blockAverage blockMatrix Matrix.permanent
      exact (continuous_finsetSum _ fun σ _ ↦ continuous_finsetProd _ fun j _ ↦
        continuous_apply (j.1,(σ j).1)).div_const _
    exact fun y hy ↦ (div_ne_zero_iff.mp (disc_poleFree hm hy).ratio_ne).2
  obtain ⟨g,hg,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hc isOpen_ball hd
    (fun ⟨_,hy,h⟩ ↦ (disc_poleFree hm hy).ratio_ne h)
  refine ⟨fun y ↦ g y - g 1,hg.sub continuousOn_const,sub_self _,fun y hy ↦ ?_⟩
  rw [Complex.exp_sub,show Complex.exp (g 1) = 1 from (he h₁).trans ratio_one,div_one]
  exact he hy

def logRatio (z : Cell m → ℂ) := if h : 0 < m then (branch_exists h).choose z else 0

theorem logRatio_cont (hm : 0 < m) : ContinuousOn logRatio (logDisc m) := by
  simpa only [show (logRatio (m := m)) = (branch_exists hm).choose by
    funext y; simp [logRatio,hm]] using (branch_exists hm).choose_spec.1

theorem logRatio_one : logRatio (1 : Cell m → ℂ) = 0 := by
  by_cases hm : 0 < m
  · simpa [logRatio,hm] using (branch_exists hm).choose_spec.2.1
  simp [logRatio,hm]

theorem exp_logRatio (hm : 0 < m) (hz : z ∈ logDisc m) :
    Complex.exp (logRatio z) = comparisonRatio z := by
  simpa [logRatio,hm] using (branch_exists hm).choose_spec.2.2 z hz

theorem logRatio_regular (hm : 0 < m) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/10^7) :
    regular 1 r (logRatio (m := m)) := by
  have hf : regular 1 r (comparisonRatio (m := m)) := by
    have he : frozenRatio (∅ : Finset (Cell m)) 1 = comparisonRatio := by
      funext y; simp [frozenRatio,show freeze ∅ 1 y = y by funext i; simp [freeze]]
    rw [← he]
    exact frozen_regular hm hr (by simp; linarith) (by simp)
  intro y hy j a ha
  let _ : DecidableEq (Cell m) := fun a b ↦ Classical.propDecidable (a = b)
  let u := fun b ↦ update y j b
  have hu : Continuous u := (continuous_update (A := fun _ ↦ ℂ) j).comp
    ((continuous_const (y := y)).prodMk continuous_id)
  have hm' : u a ∈ logDisc m := in_logDisc.mpr fun e ↦
    ball_subset_ball (show 64*r ≤ 64*(1/10^7) by linarith) ((hy.update_mem (j := j) ha) e)
  have hc := ((logRatio_cont hm).continuousAt (isOpen_ball.mem_nhds hm')).comp
    (x := a) hu.continuousAt
  have hd := (hf y hy j).differentiableAt (isOpen_ball.mem_nhds ha)
  apply (branch_deriv hc _ hd.hasDerivAt).differentiableAt.differentiableWithinAt
  exact (hu.continuousAt.eventually (isOpen_ball.eventually_mem hm')).mono
    fun _ hb ↦ exp_logRatio hm hb

end
end
end Sudoku.Mesh
