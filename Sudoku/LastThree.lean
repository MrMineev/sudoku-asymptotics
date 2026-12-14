module

public import Sudoku.FirstCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Remove degrees two and three from the coefficient estimate -/

namespace Sudoku.Mesh
@[expose] public section
open Filter Topology Finset
noncomputable section

private def scaledPair (x : ℂ) :=
  (1-x)^2 / (2*(1-x^3)) -
    4*(1-x)^2*(1+x)*(2-x-x^2-x^3)/(3*(1-x^3)*(1-2*x^3))

private theorem scaledPair_eq {m : ℕ} (hm : 3 ≤ m) :
    scaledPair (m:ℂ)⁻¹ = (m:ℂ) * (sparseCoeff m 2 + sparseCoeff m 3 + (m:ℂ)/2 - 1/2) := by
  have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₃ : 3 ≤ m^3 := hm.trans (Nat.le_self_pow (by decide) _)
  have h₁ : (m:ℂ)^3 - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show m^3 ≠ 1 by omega))
  have h₂ : (m:ℂ)^3 - 2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show m^3 ≠ 2 by omega))
  rw [scaledPair,sparseCoeff_two hm,sparseCoeff_three hm,axisValue,axisValue]
  rw [show 1 - (m:ℂ)⁻¹^3 = ((m:ℂ)^3-1)/(m:ℂ)^3 by field_simp,
    show 1 - 2*(m:ℂ)⁻¹^3 = ((m:ℂ)^3-2)/(m:ℂ)^3 by field_simp]
  field_simp
  ring

theorem first_pair_limit :
    Tendsto (fun m : ℕ ↦ (m:ℂ) * (sparseCoeff m 2 + sparseCoeff m 3 + (m:ℂ)/2 - 1/2))
      atTop (𝓝 (-13/6)) := by
  have ha : ContinuousAt scaledPair 0 := by
    unfold scaledPair
    fun_prop (disch := norm_num)
  have ht : Tendsto (fun m : ℕ ↦ (m:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have he := ha.tendsto.comp ht
  rw [show scaledPair 0 = -13/6 by norm_num [scaledPair]] at he
  exact he.congr' ((eventually_ge_atTop 3).mono fun _ h ↦ scaledPair_eq h)

def LastThreeEstimate : Prop :=
  Tendsto (fun m : ℕ ↦ (m:ℂ) *
    (sparseCoeff m 4 + sparseCoeff m 5 + sparseCoeff m 6 - 1/4)) atTop (𝓝 (25/12))

theorem sparse_iff_last_three : SparseEstimate ↔ LastThreeEstimate := by
  let p := fun m : ℕ ↦ (m:ℂ) * (sparseCoeff m 2 + sparseCoeff m 3 + (m:ℂ)/2 - 1/2)
  let q := fun m : ℕ ↦ (m:ℂ) * (sparseCoeff m 4 + sparseCoeff m 5 + sparseCoeff m 6 - 1/4)
  let s := fun m : ℕ ↦ (m:ℂ) * ((∑ n ∈ Ico 2 7, sparseCoeff m n) - Sudoku.exponent m)
  have he : ∀ᶠ m in atTop, s m = p m + q m + 1/12 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [s,p,q,sum_Ico_eq_sub _ (by decide : 2 ≤ 7),sum_range_succ,
      Sudoku.exponent]
    push_cast
    field_simp
    ring
  change Tendsto s atTop (𝓝 0) ↔ Tendsto q atTop (𝓝 (25/12))
  have hp : Tendsto p atTop (𝓝 (-13/6)) := first_pair_limit
  constructor
  · intro h
    have ht := (h.sub hp).sub_const (1/12)
    rw [show (0:ℂ) - -13/6 - 1/12 = 25/12 by ring] at ht
    apply ht.congr'
    filter_upwards [he] with m h
    rw [h]
    ring
  · intro h
    have ht := (hp.add h).add_const (1/12)
    rw [show (-13:ℂ)/6 + 25/12 + 1/12 = 0 by ring] at ht
    exact ht.congr' (he.mono fun _ h ↦ h.symm)

theorem statement_of_last_three (hc : LastThreeEstimate) (hg : GraphEstimate) :
    SudokuTarget.Statement := statement_of_sparse (sparse_iff_last_three.mpr hc) hg

end
end
end Sudoku.Mesh
