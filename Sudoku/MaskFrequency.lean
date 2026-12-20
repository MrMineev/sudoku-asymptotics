module

public import Sudoku.MaskSeries

/-! # Summing the Fourier energy over a whole level of the mask lattice -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Letters Real
open scoped Classical
noncomputable section
variable {m : ℕ} {δ u v : ℝ} {z : Cell m → ℂ}

def rows (m n : ℕ) := if n = 1 then 0 else rowWeight m n

def columns (δ : ℝ) (z : Cell m → ℂ) (n : ℕ) :=
  if n = 1 then 0 else (4 * budget δ z n)^n

theorem rows_nn (m n : ℕ) : 0 ≤ rows m n := by
  unfold rows rowWeight
  split <;> positivity

theorem columns_nn (hδ : 0 < δ) (z : Cell m → ℂ) (n : ℕ) : 0 ≤ columns δ z n := by
  unfold columns budget letterBudget deviation centreScale
  split <;> positivity

theorem single_row {p : Mask m} {i : Fin m} (hi : (p i).card = 1)
    (z : Cell m → ℂ) (c : Centres m) : outputEnergy (atFrequency z c) p = 0 := by
  have he (r : Sample m) (x : Labels m) : observation c r p x = 0 := by
    apply prod_eq_zero (mem_univ i)
    simp [sample,component_singleton hi]
  simp [outputEnergy,atFrequency,Finset.sum_apply,he]

def price (m : ℕ) (δ : ℝ) := letterCost δ ^ 2 * exp 1 / m

def base (z : Cell m → ℂ) := (‖(permMatrix z).permanent‖ ^ (m^2)) ^ 2

theorem weighted_frequency (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (p : Mask m) :
    outputEnergy (atFrequency z (marginal z)) p ≤
      base z * price m δ ^ markCount p * weight (rows m) (columns δ z) p := by
  have hn : 0 ≤ base z * price m δ ^ markCount p * weight (rows m) (columns δ z) p := by
    have hw := mul_nonneg (prod_nonneg (s := univ) fun i _ ↦ rows_nn m (p i).card)
      (prod_nonneg (s := univ) fun s _ ↦ columns_nn hδ z (active p s).card)
    exact mul_nonneg (by unfold base price; positivity) hw
  by_cases hr : ∀ i, (p i).card ≠ 1
  · apply (frequency_explicit hm hz hδ h₁ hp p).trans
    split
    · rename_i hc
      unfold Paired at hc
      simp only [weight,rows,columns,hr,hc,ite_false,base,price]
      exact le_of_eq (by ring)
    exact hn
  push Not at hr
  obtain ⟨i,hi⟩ := hr
  rw [single_row hi]
  exact hn

def energy (z : Cell m → ℂ) (A : ℕ) :=
  ∑ p ∈ level m A, outputEnergy (atFrequency z (marginal z)) p

theorem level_bound (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (A : ℕ) :
    (u*v)^A * energy z A ≤ base z * price m δ ^ A * A.factorial *
      (series (m^2) (rows m) u ^ m * series m (columns δ z) v ^ (m^2)) := by
  rw [mul_assoc (base z * _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (series_bound (rows_nn m) (columns_nn hδ z) hu hv m A) (by unfold base price; positivity))
  rw [mul_left_comm,energy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun p hp' ↦ by
    simpa only [(mem_filter.mp hp').2] using weighted_frequency hm hz hδ h₁ hp p

end
end
end Sudoku.Network.Masking
