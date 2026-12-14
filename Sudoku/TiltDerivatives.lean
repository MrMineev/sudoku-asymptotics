module

public import Sudoku.CumulantStep
public import Sudoku.StableAverage
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Ring

/-! # Cumulants of the quotient of two exponential sums -/

namespace Sudoku.AnalyticWeights
@[expose] public section
open Finset Function Metric Filter
open scoped Classical Topology
noncomputable section
variable {ι J : Type} [Fintype ι] [Fintype J] {x p : ι → ℂ} {c : ℂ} {r : ℝ}

def tiltAvg (x p : ι → ℂ) (f : (J → ℂ) → ℂ) (S : Finset J) (z : J → ℂ) (a : ℂ) :=
  partialAvg x p S (fun y ↦ Complex.exp (a * f y)) z

variable (x p) (f : (J → ℂ) → ℂ) (S : Finset J) (z : J → ℂ)

private theorem tilt_deriv (n : ℕ) (a : ℂ) :
    HasDerivAt (fun b ↦ partialAvg x p S (fun y ↦ Complex.exp (b * f y) * f y ^ n) z)
      (partialAvg x p S (fun y ↦ Complex.exp (a * f y) * f y ^ (n+1)) z) a := by
  unfold partialAvg
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.const_mul
  let v := f (fixCells x S k z)
  simpa only [id_eq,one_mul,mul_assoc,← pow_succ'] using
    (((hasDerivAt_id' a).mul_const v).cexp.mul_const (v^n))

theorem tilt_differentiable : Differentiable ℂ (tiltAvg x p f S z) := by
  intro a
  unfold tiltAvg
  simpa only [pow_zero,mul_one] using (tilt_deriv x p f S z 0 a).differentiableAt

theorem tilt_moment (n : ℕ) :
    iteratedDeriv n (tiltAvg x p f S z) 0 = moment x p f S z n := by
  have he (l : ℕ) : iteratedDeriv l (tiltAvg x p f S z) =
      fun a ↦ partialAvg x p S (fun y ↦ Complex.exp (a * f y) * f y ^ l) z := by
    induction l with
    | zero => unfold tiltAvg; simp
    | succ l ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun a ↦ (tilt_deriv x p f S z l a).deriv
  simp only [he,zero_mul,Complex.exp_zero,one_mul,moment]

variable {x p}

theorem LocalLaw.tilt_zero (h : LocalLaw x p c r) : tiltAvg x p f S z 0 = 1 := by
  have hm := Fintype.prod_sum (fun _ : J ↦ p)
  simp only [h.mass,prod_const_one] at hm
  simpa only [tiltAvg,partialAvg,zero_mul,Complex.exp_zero,mul_one] using hm.symm

def jet (F : ℂ → ℂ) (n : ℕ) := iteratedDeriv n F 0

theorem quotient_cumulants {F H : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hh : Differentiable ℂ H) (hf₀ : F 0 = 1) (hh₀ : H 0 = 1) :
    let M := jet F
    let N := jet H
    let D := jet (F / H)
    M 1 - N 1 = D 1 ∧
    second (M 1) (M 2) - second (N 1) (N 2) = second (D 1) (D 2) ∧
    third (M 1) (M 2) (M 3) - third (N 1) (N 2) (N 3) = third (D 1) (D 2) (D 3) := by
  have hn : H 0 ≠ 0 := by simp [hh₀]
  have he : F =ᶠ[𝓝 0] (F / H) * H := by
    filter_upwards [hh.continuous.continuousAt.eventually_ne hn] with a ha
    exact (div_mul_cancel₀ _ ha).symm
  have hd : AnalyticAt ℂ (F / H) 0 := (hf.analyticAt 0).div (hh.analyticAt 0) hn
  have hp (n : ℕ) : jet F n = ∑ i ∈ range (n+1),
      n.choose i * jet (F / H) i * jet H (n-i) :=
    (he.iteratedDeriv_eq n).trans (iteratedDeriv_mul hd.contDiffAt (hh.analyticAt 0).contDiffAt)
  have h₀ : jet (F / H) 0 = 1 := by simp [jet,hf₀,hh₀]
  have h₁ : jet H 0 = 1 := by simp [jet,hh₀]
  have e₁ := hp 1
  have e₂ := hp 2
  have e₃ := hp 3
  norm_num [sum_range_succ,Nat.choose,h₀,h₁] at e₁ e₂ e₃
  dsimp only
  rw [e₁,e₂,e₃]
  unfold second third
  exact ⟨by ring,by ring,by ring⟩

end
end
end Sudoku.AnalyticWeights
