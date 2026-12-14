module

public import Sudoku.AxisValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact quadratic and cubic coefficients of the full radial cumulants -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m n : ℕ}

theorem cellMoment_zero (hm : 2 ≤ m) : cellMoment m 0 = 1 := by
  have hp : 0 < m := by omega
  exact moment_zero hp (Complex.isPrimitiveRoot_exp (m^4) (by positivity))
    (by nlinarith [show 4 ≤ m^2 by nlinarith])

theorem cellMoment_pair (hm : 2 ≤ m) :
    cellMoment m 2 = -1 / (m:ℂ) ∧ cellMoment m 3 = 2 / (m:ℂ)^2 := by
  have hp : 0 < m := by omega
  have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he (k : ℕ) (hk : k ≤ 1) : (m:ℂ)*cellMoment m (k+2) =
      -((k:ℂ)+1)*(cellMoment m (k+1) + cellMoment m k) :=
    moment_step hp (Complex.isPrimitiveRoot_exp (m^4) (by positivity))
      (by nlinarith [show 4 ≤ m^2 by nlinarith])
  have a := he 0 (by decide)
  have b := he 1 (by decide)
  norm_num [cellMoment_one hm,cellMoment_zero hm] at a b
  constructor
  · field_simp
    linear_combination a
  · field_simp
    linear_combination (m:ℂ) * b - 2*a

theorem weight_const (hm : 2 ≤ m) (e : Cell m) (n : ℕ) :
    tupleWeight (fun _ : Fin n ↦ e) = cellMoment m n := by
  rw [tupleWeight,prod_eq_single e]
  · simp [multiplicity_const]
  · intro j _ h
    simp [multiplicity_const,Ne.symm h,cellMoment_zero hm]
  · simp

theorem sum_one_cell (hn : n ∈ Icc 2 3) (f : (Fin n → Cell m) → ℂ) :
    (∑ t with repeated t, f t) = ∑ e, f (fun _ ↦ e) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  let i : Fin n := ⟨0,by omega⟩
  symm
  apply sum_bij' (fun e _ _ ↦ e) (fun t _ ↦ t i)
  · intro e _
    refine mem_filter.mpr ⟨mem_univ _,fun j ↦ ?_⟩
    rw [multiplicity_const]
    split <;> omega
  · exact fun _ _ ↦ mem_univ _
  · exact fun _ _ ↦ rfl
  · intro t ht
    have h := support_le t (mem_filter.mp ht).2
    have hc : (univ.image t).card ≤ 1 := by omega
    funext j
    exact card_le_one.mp hc _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j))
  · exact fun _ _ ↦ rfl

theorem sparseJet_axis (hm : 3 ≤ m) (hn : n ∈ Icc 2 3) (r : ℕ) :
    sparseJet m (r+1) n = (m:ℂ)^2 * cellMoment m n *
      (if r = 0 then axisValue m n else 0) := by
  have hn' : n ∈ Icc 1 3 := Icc_subset_Icc (by decide) le_rfl hn
  rw [sparseJet,sum_one_cell hn]
  simp only [weight_const (show 2 ≤ m by omega),axis_mixed hm _ hn',sum_const,card_univ,
    Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

theorem sparseCoeff_axis (hm : 3 ≤ m) (hn : n ∈ Icc 2 3) :
    sparseCoeff m n = (m:ℂ)^2 * cellMoment m n * axisValue m n / n.factorial := by
  have h : 2 ≤ m := by omega
  have a := sparseJet_axis hm hn 0
  have b := sparseJet_axis hm hn 1
  have c := sparseJet_axis hm hn 2
  norm_num at a b c
  unfold sparseCoeff jetCumulants
  rw [a,b,c]
  have ht : n = 2 ∨ n = 3 := by have := mem_Icc.mp hn; omega
  rcases ht with rfl|rfl <;>
    simp [jetProduct,sum_range_succ,sparseJet_one,sparseJet_zero h (by decide : 1 ≠ 0),
      sparseJet_zero h (by decide : 2 ≠ 0)]

theorem sparseCoeff_two (hm : 3 ≤ m) :
    sparseCoeff m 2 = -(m:ℂ)/2 * axisValue m 2 := by
  have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sparseCoeff_axis hm (by simp),(cellMoment_pair (by omega)).1]
  norm_num [Nat.factorial]
  field_simp

theorem sparseCoeff_three (hm : 3 ≤ m) :
    sparseCoeff m 3 = axisValue m 3 / 3 := by
  have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sparseCoeff_axis hm (by simp),(cellMoment_pair (by omega)).2]
  norm_num [Nat.factorial]
  field_simp
  ring

end
end
end Sudoku.Mesh
