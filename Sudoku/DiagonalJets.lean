module

public import Sudoku.LogSplit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Ring

/-! # One-coordinate logarithmic derivatives through order three -/

namespace Sudoku.Mesh
@[expose] public section
open Filter Topology Finset AnalyticWeights
open scoped Classical
noncomputable section
variable {m n : ℕ}

theorem log_jet_step {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (h : f 0 = 1) (n : ℕ) :
    jet f (n+1) = jetProduct (jet f) (fun k ↦ jet (fun z ↦ Complex.log (f z)) (k+1)) n := by
  let g := fun z ↦ Complex.log (f z)
  have hs : f 0 ∈ Complex.slitPlane := by simp [h]
  have hg : AnalyticAt ℂ g 0 := ha.clog hs
  have he : deriv f =ᶠ[𝓝 0] f * deriv g := by
    filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hs)] with z hz hsz
    rw [Pi.mul_apply,show deriv g z = _ from (hz.differentiableAt.hasDerivAt.clog hsz).deriv,
      mul_div_cancel₀ _ (Complex.slitPlane_ne_zero hsz)]
  unfold jetProduct jet
  simp only [iteratedDeriv_succ']
  exact (he.iteratedDeriv_eq n).trans (iteratedDeriv_mul ha.contDiffAt hg.deriv.contDiffAt)

theorem log_jet_three {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (h : f 0 = 1) :
    let L := jet (fun z ↦ Complex.log (f z))
    L 1 = jet f 1 ∧ L 2 = 2 * second (jet f 1) (jet f 2) ∧
      L 3 = 6 * third (jet f 1) (jet f 2) (jet f 3) := by
  have h₀ : jet f 0 = 1 := by simp [jet,h]
  have e₁ := log_jet_step ha h 0
  have e₂ := log_jet_step ha h 1
  have e₃ := log_jet_step ha h 2
  norm_num [jetProduct,sum_range_succ,Nat.choose,h₀] at e₁ e₂ e₃
  dsimp only
  rw [e₃,e₂,e₁]
  unfold second third
  exact ⟨rfl,by ring,by ring⟩

theorem multiplicity_const {J : Type} [DecidableEq J] (e j : J) (n : ℕ) :
    multiplicityAt (fun _ : Fin n ↦ e) j = if e = j then n else 0 := by
  by_cases h : e = j <;> simp [multiplicityAt,h]

theorem margin_const (d : ℕ) (i : Fin m) (n : ℕ) :
    marginFactor d (fun _ : Fin n ↦ i) = d.descFactorial n := by
  rw [marginFactor,prod_eq_single i]
  · simp [multiplicity_const]
  · intro j _ h
    simp [multiplicity_const,Ne.symm h]
  · simp

def diagonal (m d n : ℕ) : ℂ :=
  (d.descFactorial n : ℂ)^2 / (m*d).descFactorial n

theorem matching_const (d : ℕ) (e : Cell m) (n : ℕ) :
    matchingJet d (fun _ : Fin n ↦ e) = diagonal m d n := by
  simp only [matchingJet,Function.comp_def,margin_const,Fintype.card_fin,diagonal,sq]

def axis (e : Cell m) (a : ℂ) : Cell m → ℂ := a • Pi.single e 1

theorem axis_analytic {f : (Cell m → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (e : Cell m) :
    AnalyticAt ℂ (f ∘ axis e) 0 := by
  have he : AnalyticAt ℂ f (axis e 0) := by simpa [axis] using hf
  exact he.comp (analyticAt_id.fun_smul analyticAt_const)

theorem axis_jet {f : (Cell m → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (e : Cell m) (n : ℕ) :
    jet (f ∘ axis e) n = mixedJet f (fun _ : Fin n ↦ e) := by
  classical
  unfold jet mixedJet
  have hs : axis e = fun a : ℂ ↦ a • (Pi.single e 1 : Cell m → ℂ) := rfl
  rw [hs,Function.comp_def,ray_deriv hf]
  congr 2
  funext i j
  simp [Pi.single_apply]

theorem axis_split (hm : 0 < m) (e : Cell m) (n : ℕ) :
    jet (logPower 1 ∘ axis e) n =
      (m:ℂ)^2 * jet (fun z ↦ Complex.log (smallP (axis e z))) n -
        jet (fun z ↦ Complex.log (largeP (axis e z))) n := by
  have ht : Tendsto (axis e) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (axis e) 0 := continuousAt_id.smul continuousAt_const
    have ht := hc.tendsto
    rwa [show axis e 0 = 0 by simp [axis]] at ht
  have hs := (axis_analytic smallP_analytic e).clog (by simp [axis])
  have hl := (axis_analytic largeP_analytic e).clog (by simp [axis])
  unfold jet
  refine (((log_split hm).comp_tendsto ht).iteratedDeriv_eq n).trans ?_
  exact (iteratedDeriv_fun_sub (contDiffAt_const.mul hs.contDiffAt) hl.contDiffAt).trans
    (congrArg (fun x ↦ x - _) (iteratedDeriv_const_mul _ hs.contDiffAt))

def axisLog (m d : ℕ) : ℕ → ℂ
  | 1 => diagonal m d 1
  | 2 => 2 * second (diagonal m d 1) (diagonal m d 2)
  | 3 => 6 * third (diagonal m d 1) (diagonal m d 2) (diagonal m d 3)
  | _ => 0

theorem axis_log_jet (hm : 3 ≤ m) (e : Cell m) (hn : n ∈ Icc 1 3) :
    jet (logPower 1 ∘ axis e) n = (m:ℂ)^2 * axisLog m 1 n - axisLog m (m^2) n := by
  have hp : m ≤ m^3 := Nat.le_self_pow (by decide) _
  have hs (k : ℕ) (hk : k ≤ 3) : jet (smallP ∘ axis e) k = diagonal m 1 k := by
    rw [axis_jet smallP_analytic]
    exact (small_jet (hk.trans hm) _).trans (matching_const _ e _)
  have hl (k : ℕ) (hk : k ≤ 3) : jet (largeP ∘ axis e) k = diagonal m (m^2) k := by
    rw [axis_jet largeP_analytic]
    exact (large_jet ((hk.trans hm).trans hp) _).trans (matching_const _ e _)
  have a := log_jet_three (axis_analytic smallP_analytic e) (by simp [axis])
  have b := log_jet_three (axis_analytic largeP_analytic e) (by simp [axis])
  dsimp only at a b
  rw [axis_split (by omega)]
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have h : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl|rfl|rfl <;>
    simp only [← Function.comp_apply (f := smallP) (g := axis e),
      ← Function.comp_apply (f := largeP) (g := axis e),a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,
      hs 1 (by decide),hs 2 (by decide),hs 3 (by decide),hl 1 (by decide),hl 2 (by decide),
      hl 3 (by decide),axisLog]

end
end
end Sudoku.Mesh
