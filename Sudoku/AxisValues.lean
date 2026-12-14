module

public import Sudoku.DiagonalJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact derivatives in one cell, including cancellation of the linear term -/

namespace Sudoku.Mesh
@[expose] public section
open Finset AnalyticWeights
open scoped Classical
noncomputable section
variable {m n : ℕ}

def axisValue (x : ℂ) : ℕ → ℂ
  | 2 => (x-1)^2*(x+1)/(x^3-1)
  | 3 => -4*(x-1)^2*(x+1)*(2*x^3-x^2-x-1)/(x*(x^3-2)*(x^3-1))
  | _ => 0

private theorem diagonal_large (hm : 3 ≤ m) :
    let x := (m:ℂ)
    diagonal m (m^2) 1 = x ∧
    diagonal m (m^2) 2 = x*(x^2-1)^2/(x^3-1) ∧
    diagonal m (m^2) 3 = x*(x^2-1)^2*(x^2-2)^2/((x^3-1)*(x^3-2)) := by
  have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₂ : 3 ≤ m^2 := by nlinarith
  have h₃ : 3 ≤ m^3 := hm.trans (Nat.le_self_pow (by decide) _)
  have h₁ : (m:ℂ)^3 - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show m^3 ≠ 1 by omega))
  have h₄ : (m:ℂ)^3 - 2 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show m^3 ≠ 2 by omega))
  simp only [diagonal,← pow_succ',Nat.descFactorial_succ,Nat.descFactorial_zero,
    Nat.sub_zero,Nat.cast_mul,Nat.cast_sub (show 1 ≤ m^2 by omega),
    Nat.cast_sub (show 2 ≤ m^2 by omega),Nat.cast_sub (show 1 ≤ m^3 by omega),
    Nat.cast_sub (show 2 ≤ m^3 by omega),Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  constructor
  · field_simp
  constructor <;> field_simp <;> ring

theorem axis_value (hm : 3 ≤ m) (e : Cell m) (hn : n ∈ Icc 1 3) :
    jet (logPower 1 ∘ axis e) n = axisValue m n := by
  have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₃ : 3 ≤ m^3 := hm.trans (Nat.le_self_pow (by decide) _)
  have h₁ : (m:ℂ)^3 - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show m^3 ≠ 1 by omega))
  have h₄ : (m:ℂ)^3 - 2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show m^3 ≠ 2 by omega))
  have hs : diagonal m 1 1 = 1 / (m:ℂ) := by simp [diagonal]
  have ht : diagonal m 1 2 = 0 := by norm_num [diagonal,Nat.descFactorial]
  have hu : diagonal m 1 3 = 0 := by norm_num [diagonal,Nat.descFactorial]
  obtain ⟨a,b,c⟩ := diagonal_large hm
  rw [axis_log_jet hm e hn]
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl|rfl|rfl <;>
    simp only [axisLog,axisValue,second,third,hs,ht,hu,a,b,c] <;> field_simp <;> ring

private theorem power_vanish (hm : 3 ≤ m) (e : Cell m) (r : ℕ) (hn : n ≤ 3) :
    jet (logPower (r+2) ∘ axis e) n = 0 := by
  let f := logPower (m := m) 1 ∘ axis e
  let g := logPower (m := m) (r+1) ∘ axis e
  have hf := axis_analytic (logPower_analytic (show 0 < m by omega) 1) e
  have hg := axis_analytic (logPower_analytic (show 0 < m by omega) (r+1)) e
  have h₀ : jet f 0 = 0 := by simp [f,jet,logPower,axis,logRatio_one]
  have h₁ : jet f 1 = 0 := axis_value hm e (by simp)
  have k₀ : jet g 0 = 0 := by simp [g,jet,logPower,axis,logRatio_one]
  have k₁ : jet g 1 = 0 := by
    have he : g = f * (logPower r ∘ axis e) := by
      ext x
      simp [g,f,logPower,pow_succ']
    have hv := axis_analytic (logPower_analytic (show 0 < m by omega) r) e
    rw [he,jet,iteratedDeriv_mul hf.contDiffAt hv.contDiffAt]
    change jetProduct (jet f) (jet (logPower r ∘ axis e)) 1 = 0
    simp [jetProduct,sum_range_succ,h₀,h₁]
  have he : logPower (r+2) ∘ axis e = f * g := by
    ext x
    simp [g,f,logPower,pow_succ']
  rw [he,jet,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
  change jetProduct (jet f) (jet g) n = 0
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  have hc : i = 0 ∨ i = 1 ∨ n-i = 0 ∨ n-i = 1 := by omega
  rcases hc with h|h|h|h <;> simp [h,h₀,h₁,k₀,k₁]

theorem axis_mixed (hm : 3 ≤ m) (e : Cell m) (hn : n ∈ Icc 1 3) (r : ℕ) :
    mixedJet (logPower (r+1)) (fun _ : Fin n ↦ e) =
      if r = 0 then axisValue m n else 0 := by
  rw [← axis_jet (logPower_analytic (by omega) _)]
  cases r with
  | zero => exact axis_value hm e hn
  | succ r => exact power_vanish hm e r (mem_Icc.mp hn).2

end
end
end Sudoku.Mesh
