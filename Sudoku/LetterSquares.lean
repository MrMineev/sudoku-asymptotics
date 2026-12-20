module

public import Sudoku.MarginalResidual
import Mathlib.Algebra.Order.Chebyshev

/-! # Squared mass of the free letters -/

namespace Sudoku.Network
@[expose] public section
open Finset Real
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {δ H : ℝ}

def deviation (z : Cell m → ℂ) := (∑ j, ∑ y, ‖z (j,y) - 1‖ ^ 2) / m

private theorem cs (f : Fin m → ℝ) :
    (∑ j, f j)^2 ≤ (m : ℝ) * ∑ j, (f j)^2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := f)

theorem variation_square (z : Cell m → ℂ) (y : Fin m) :
    Plan.variation (permMatrix z) y ^ 2 ≤
      (m : ℝ)^2 * ∑ j, ∑ r, (2 * ‖z (j,y)-1‖^2 + 2 * ‖z (j,r)-1‖^2) := by
  unfold Plan.variation
  apply (cs _).trans
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  apply (cs _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro r _
  change ‖z (j,y) - z (j,r)‖ ^ 2 ≤ _
  have ht := norm_sub_le (z (j,y)-1) (z (j,r)-1)
  rw [sub_sub_sub_cancel_right] at ht
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  nlinarith [sq_nonneg (‖z (j,y)-1‖ - ‖z (j,r)-1‖)]

theorem variation_squares (hm : 0 < m) (z : Cell m → ℂ) :
    ∑ y, (Plan.variation (permMatrix z) y / (m : ℝ)^2)^2 ≤ 4 * deviation z := by
  simp_rw [div_pow]
  rw [← sum_div,div_le_iff₀ (by positivity)]
  apply (sum_le_sum fun y _ ↦ variation_square z y).trans
  rw [← mul_sum,sum_comm]
  have h (j : Fin m) : (∑ y, ∑ r, (2 * ‖z (j,y)-1‖^2 + 2 * ‖z (j,r)-1‖^2)) =
      4 * m * ∑ y, ‖z (j,y)-1‖^2 := by
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum]
    ring
  simp_rw [h]
  rw [← mul_sum,deviation]
  field_simp
  linarith

def letterWeight (δ H : ℝ) (z : Cell m → ℂ) (a : ℕ) (y : Fin m) :=
  √(a / (m / H)) + (2 / δ + H^2) * (Plan.variation (permMatrix z) y / (m : ℝ)^2)

theorem factor_le_weight (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (H : ℝ) (a : ℕ) (j y : Fin m) :
    letterFactor H z (marginal z) a j y ≤ letterWeight δ H z a y := by
  unfold letterFactor letterWeight
  apply le_trans (add_le_add_left (add_le_add_right (marginal_residual hm hz hδ hp j y) _) _)
  rw [div_pow,div_div_eq_mul_div _ ((m : ℝ)^2)]
  exact le_of_eq (by ring)

def letterBudget (δ H D : ℝ) (a : ℕ) := 2 * a * H + 8 * (2 / δ + H^2)^2 * D

theorem weight_squares (hm : 0 < m) (hH : 0 < H) (δ : ℝ) (z : Cell m → ℂ) (a : ℕ) :
    ∑ y, (letterWeight δ H z a y)^2 ≤ letterBudget δ H (deviation z) a := by
  have h (u v : ℝ) : (u + v)^2 ≤ 2*u^2 + 2*v^2 := by nlinarith [sq_nonneg (u-v)]
  unfold letterWeight
  apply (sum_le_sum fun _ _ ↦ h _ _).trans
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Real.sq_sqrt (show 0 ≤ (a : ℝ) / (m / H) by positivity),mul_pow (2/δ+H^2),← mul_sum]
  have he : (m : ℝ) * (2 * ((a : ℝ) / (m / H))) = 2 * a * H := by field_simp
  rw [he,letterBudget]
  apply add_le_add_right
  have hv := mul_le_mul_of_nonneg_left (variation_squares hm z) (sq_nonneg (2/δ+H^2))
  linarith

def freeWeight (f : Fin m → ℝ) (P : Finset (Fin m)) (y : Fin m) :=
  if y ∈ P then 1 else f y

theorem free_squares (f : Fin m → ℝ) (P : Finset (Fin m)) :
    ∑ y, (freeWeight f P y)^2 ≤ P.card + ∑ y, (f y)^2 := by
  have he : (P.card : ℝ) = ∑ y, if y ∈ P then (1 : ℝ) else 0 := by simp
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases h : y ∈ P
  · simp [freeWeight,h,sq_nonneg]
  · simp [freeWeight,h]

end
end
end Sudoku.Network
