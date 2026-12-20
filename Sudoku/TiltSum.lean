module

public import Sudoku.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction of the gauge-close intermediate sum to two scalar sums -/

namespace Sudoku.Mesh
@[expose] public section
open Real Finset
open scoped Classical
noncomputable section
variable {m K q : ℕ} {ζ : ℂ} {ρ δ : ℝ}

def scalar (ζ : ℂ) (q : ℕ) (r : ℝ) := ∑ j : Fin q, kernel r (ζ ^ j.val)

def cost (ζ : ℂ) (q m : ℕ) (ρ : ℝ) :=
  max (scalar ζ q (m - 302120960)) (exp (-1) * scalar ζ q (m / 5)) +
    exp (-tilt m ρ) * scalar ζ q (m / 5)

theorem cell_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hr : 0 ≤ ρ) (B : Finset (Line m)) (e : Cell m) :
    (∑ j : Fin q, exp (exponent m ρ (hits B e) (ζ ^ j.val))) ≤ cost ζ q m ρ := by
  have hu (j : Fin q) : ‖ζ ^ j.val‖ = 1 := by rw [norm_pow, hz.norm'_eq_one (NeZero.ne q), one_pow]
  apply (sum_le_sum fun j _ ↦ cell_bound hm hr (hu j) (hits_cases B e)).trans
  rw [sum_add_distrib, ← mul_sum, cost]
  apply add_le_add _ le_rfl
  by_cases h : hits B e = 0
  · simp only [ite_eq_left h]
    exact le_max_left _ _
  · simp only [ite_eq_right h, ← mul_sum]
    exact le_max_right _ _

theorem weight_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hr : 0 ≤ ρ) (B : Finset (Line m)) :
    (∑ k : Cell m → Fin q, weight B ρ (phase ζ k)) ≤ cost ζ q m ρ ^ (m ^ 2) := by
  rw [show (∑ k : Cell m → Fin q, weight B ρ (phase ζ k)) =
      ∏ e, ∑ j : Fin q, exp (exponent m ρ (hits B e) (ζ ^ j.val)) from
    (Fintype.prod_sum (fun e (j : Fin q) ↦ exp (exponent m ρ (hits B e) (ζ ^ j.val)))).symm]
  apply (prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ (exp_pos _).le)
    (fun e _ ↦ cell_sum hz hm hr B e)).trans_eq
  rw [prod_const, card_univ, show Fintype.card (Cell m) = m ^ 2 by simp [Cell, sq]]

theorem balanced_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hr : 0 ≤ ρ) (K : ℕ) :
    (∑ k : Cell m → Fin q, (good m ∩ outliers ρ K).indicator
        (fun w ↦ ‖integrand w‖) (phase ζ k)) ≤
      exp (400000000000 * m - K * tilt m ρ) *
        (4 ^ m * cost ζ q m ρ ^ (m ^ 2)) := by
  let c := exp (400000000000 * m - K * tilt m ρ)
  have hn (B : Finset (Line m)) (w) : 0 ≤ weight B ρ w :=
    prod_nonneg fun _ _ ↦ (exp_pos _).le
  trans ∑ k : Cell m → Fin q, c * ∑ B : Finset (Line m), weight B ρ (phase ζ k)
  · apply sum_le_sum
    intro k _
    by_cases h : phase ζ k ∈ good m ∩ outliers ρ K
    · rw [Set.indicator_of_mem h]
      have hu (e) : ‖phase ζ k e‖ = 1 := by simp [phase, hz.norm'_eq_one (NeZero.ne q)]
      exact (tilted (by omega) hu h.1 h.2).trans (mul_le_mul_of_nonneg_left
        (single_le_sum (fun B _ ↦ hn B _) (mem_univ _)) (exp_pos _).le)
    · rw [Set.indicator_of_notMem h]
      exact mul_nonneg (exp_pos _).le (sum_nonneg fun B _ ↦ hn B _)
  · rw [← mul_sum, sum_comm]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply (sum_le_sum fun B _ ↦ weight_sum hz hm hr B).trans_eq
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Nat.cast_pow]
    simp only [Line, Fintype.card_sum, Fintype.card_fin, Nat.cast_ofNat, pow_add, ← mul_pow]
    norm_num

theorem close_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hq : 16 * m ^ 2 ≤ q) (hr : 0 ≤ ρ)
    (hd : 6 * (δ + 16 / q) ≤ (1 / 10000000000 : ℝ) ^ 2)
    (R : Set (Cell m → ℂ))
    (hp : ∀ k : Cell m → Fin q, phase ζ k ∉ R →
      ∀ a b : Shifts m q, rotate ζ (phase ζ k) a b ∈ outliers ρ K) :
    (∑ k : Cell m → Fin q, (Rᶜ ∩ {w | Close w δ}).indicator
      (fun w ↦ ‖integrand w‖) (phase ζ k)) ≤
      ((q : ℝ) ^ m) ^ 2 * (exp (400000000000 * m - K * tilt m ρ) *
        (4 ^ m * cost ζ q m ρ ^ (m ^ 2))) :=
  (cover_sum hz hq hd R (outliers ρ K) hp).trans
    (mul_le_mul_of_nonneg_left (balanced_sum hz hm hr K) (sq_nonneg _))

end
end
end Sudoku.Mesh
