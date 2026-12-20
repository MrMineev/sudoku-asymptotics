module

public import Sudoku.MiddleEnergy
import Mathlib.Algebra.Order.Chebyshev

/-! # Row errors for centres that do not divide by the permanent -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Real Letters
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

def linearCentre (z : Cell m → ℂ) : Centres m := fun i y ↦ z (i,y) / m
def rowError (z : Cell m → ℂ) (i : Fin m) := ∑ y, ‖z (i,y) - 1‖^2
def reserve (z : Cell m → ℂ) (n : ℕ) := n + 1 + deviation z
def surcharge (z : Cell m → ℂ) (n : ℕ) (i : Fin m) :=
  1 + √(rowError z i / reserve z n)
def ticket (z : Cell m → ℂ) (n : ℕ) (y : Fin m) :=
  letterWeight 1 10 z n y + √(reserve z n / m)

theorem rowError_nn (z : Cell m → ℂ) (i) : 0 ≤ rowError z i :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem reserve_pos (z : Cell m → ℂ) (n) : 0 < reserve z n := by
  unfold reserve deviation
  positivity

theorem ticket_nn (z : Cell m → ℂ) (n y) : 0 ≤ ticket z n y := by
  unfold ticket letterWeight Plan.variation
  positivity

theorem linear_residual (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1) (i y : Fin m) :
    ‖residual z (linearCentre z) i y‖ ≤ √(rowError z i / m) := by
  have h : residual z (linearCentre z) i y =
      z (i,y) * ((∑ j, (1 - z (i,j))) / m) := by
    simp only [residual,linearCentre,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
    have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  rw [h,norm_mul,hz,one_mul,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  simp_rw [norm_sub_rev (1 : ℂ)]
  apply le_of_sq_le_sq _ (by positivity)
  apply (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j ↦ ‖z (i,j)-1‖)).trans
  rw [card_univ,Fintype.card_fin,mul_pow,sq_sqrt (div_nonneg (rowError_nn z i) (by positivity))]
  unfold rowError
  exact le_of_eq (by field_simp)

theorem ticket_factor (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1) (n : ℕ) (i y : Fin m) :
    letterFactor 10 z (linearCentre z) n i y ≤ surcharge z n i * ticket z n y := by
  have hr := reserve_pos z n
  have ht : √(rowError z i / m) =
      √(rowError z i / reserve z n) * √(reserve z n / m) := by
    rw [← sqrt_mul (div_nonneg (rowError_nn z i) hr.le),div_mul_div_cancel₀ hr.ne']
  have h := linear_residual hm hz i y
  rw [ht] at h
  have hv : 0 ≤ Plan.variation (permMatrix z) y / (m : ℝ)^2 := by
    unfold Plan.variation; positivity
  have hw : 0 ≤ letterWeight 1 10 z n y := by unfold letterWeight; positivity
  unfold letterFactor surcharge ticket
  rw [add_mul,one_mul,mul_add,div_pow,div_div_eq_mul_div _ ((m : ℝ)^2),mul_div_right_comm]
  have hn := mul_nonneg (sqrt_nonneg (rowError z i / reserve z n)) hw
  unfold letterWeight at *
  linarith [sqrt_nonneg (reserve z n / m)]

theorem ticket_budget (hm : 0 < m) (z : Cell m → ℂ) (n : ℕ) :
    (n : ℝ) + ∑ y, ticket z n y ^ 2 ≤ 200000 * reserve z n := by
  have h (y) : ticket z n y ^ 2 ≤ 2 * letterWeight 1 10 z n y ^ 2 + 2 * (reserve z n / m) := by
    unfold ticket
    have he := sq_sqrt (div_nonneg (reserve_pos z n).le (Nat.cast_nonneg m))
    nlinarith [sq_nonneg (letterWeight 1 10 z n y - √(reserve z n / m))]
  apply (add_le_add le_rfl (sum_le_sum fun y _ ↦ h y)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_left_comm (m : ℝ),mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
  have ht := weight_squares hm (by norm_num : (0 : ℝ) < 10) 1 z n
  unfold letterBudget at ht
  unfold reserve
  linarith [show 0 ≤ deviation z by unfold deviation; positivity,Nat.cast_nonneg (α := ℝ) n]

theorem surcharge_cost (z : Cell m → ℂ) (n : ℕ) (i : Fin m) :
    surcharge z n i ^ 2 * reserve z n ≤ 2 * (reserve z n + rowError z i) := by
  have hr := reserve_pos z n
  let u := √(rowError z i / reserve z n)
  have ht : u^2 * reserve z n = rowError z i := by
    rw [show u^2 = _ from sq_sqrt (div_nonneg (rowError_nn z i) hr.le),div_mul_cancel₀ _ hr.ne']
  change (1+u)^2 * _ ≤ _
  linarith [mul_nonneg (sq_nonneg (1-u)) hr.le]

end
end
end Sudoku.Network.Masking
