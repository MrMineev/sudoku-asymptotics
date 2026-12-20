module

public import Sudoku.Normalized
public import Sudoku.LogPermanent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The quadratic term of the continued log permanent

The error is cubic and weighted by the squared column norms and their
mean. No row cost is needed: the shift in `normalized_expansion_bound`
is orthogonal to each row of the perturbation.
-/

namespace Sudoku
@[expose] public section
open Finset Matrix Set
noncomputable section
variable {n m : ℕ}

def cubicCost (E : Square ℂ m) : ℝ := ∑ i, ∑ j, ‖E i j‖ * budget E j

theorem cubicCost_eq (E : Square ℂ m) :
    cubicCost E = (∑ j, (∑ i, ‖E i j‖) * colEnergy E j) +
      (∑ i, ∑ j, ‖E i j‖) * (1 / m * energy E) := by
  simp only [cubicCost, budget, mul_add, sum_add_distrib, ← sum_mul]
  rw [sum_comm (f := fun i j ↦ ‖E i j‖ * colEnergy E j)]
  simp only [sum_mul]

def squareSum (E : Square ℂ m) : ℂ := ∑ i, ∑ j, E i j ^ 2

def quadratic (E : Square ℂ (n + 1)) : ℂ :=
  squareSum E / (2 * ((n + 1 : ℕ) : ℂ) * n)

private theorem variation_eq (A E : Square ℂ (n + 1)) :
    ((n + 1 : ℕ) : ℂ) * variation A E = ∑ i, ∑ j, E i j * weightMinor A i j := by
  rw [sum_comm, variation, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [colVariation, expand_change (A := A) (j := j) (fun _ _ h ↦ (updateCol_ne h).symm)]
  simp only [updateCol_self, div_eq_mul_inv, weightMinor, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private def remainder (A : Square ℂ (n + 1)) (i j : Fin (n + 1)) :=
  (n : ℂ) * (weightMinor A i j - 1) - (A i j - 1 - shift A i)

private theorem remainder_sum {E : Square ℂ (n + 1)} (h : Perturbation E) (t : ℝ) :
    (∑ i, ∑ j, E i j * remainder (line E t) i j) =
      (n : ℂ) * (((n + 1 : ℕ) : ℂ) * slope E t) - t * squareSum E := by
  rw [slope, variation_eq, squareSum, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have he (j) : E i j * remainder (line E t) i j =
      (n : ℂ) * (E i j * weightMinor (line E t) i j) - t * E i j ^ 2 +
        E i j * (shift (line E t) i - n) := by
    rw [remainder, show line E t i j = 1 + (t : ℂ) * E i j from rfl]
    ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h.rows, zero_mul,
    add_zero]

theorem slope_quadratic {E : Square ℂ (n + 1)} (hn : 0 < n) (h : Perturbation E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((n + 1 : ℕ) : ℝ) ^ 3 * ‖slope E t - 2 * (t : ℂ) * quadratic E‖ ≤
      57624 * cubicCost E := by
  have hb : (n : ℝ) * ‖∑ i, ∑ j, E i j * remainder (line E t) i j‖ ≤
      14406 * cubicCost E := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans
    rw [cubicCost, mul_sum, mul_sum]
    apply sum_le_sum
    intro i _
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro j _
    rw [norm_mul, mul_left_comm, mul_left_comm 14406]
    exact mul_le_mul_of_nonneg_left
      (normalized_expansion_bound hn (h.controlled ht) (line_le E ht) i j) (norm_nonneg _)
  let r := slope E t - 2 * (t : ℂ) * quadratic E
  have hr : (n : ℂ) * (((n + 1 : ℕ) : ℂ) * slope E t) - t * squareSum E =
      (n : ℂ) * ((n + 1 : ℕ) : ℂ) * r := by
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hm : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    unfold r quadratic
    field_simp
  rw [remainder_sum h, hr, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hb
  have hm : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by
    rw [Nat.cast_succ]
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  change ((n + 1 : ℕ) : ℝ) ^ 3 * ‖r‖ ≤ _
  linarith only [hb, mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
    (show 0 ≤ ((n + 1 : ℕ) : ℝ) * ‖r‖ by positivity)]

theorem logPer_quadratic {E : Square ℂ (n + 1)} (hn : 0 < n) (h : Perturbation E) :
    ((n + 1 : ℕ) : ℝ) ^ 3 * ‖logPer E 1 - quadratic E‖ ≤ 57624 * cubicCost E := by
  let f (t : ℝ) := logPer E t - (t : ℂ) * t * quadratic E
  let g (t : ℝ) := slope E t - 2 * (t : ℂ) * quadratic E
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt f (g t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hc := (hasDerivAt_id' t).ofReal_comp
    apply ((logPer_deriv h ht).fun_sub ((hc.fun_mul hc).mul_const (quadratic E))).congr_deriv
    unfold g
    rw [Complex.ofReal_one]
    ring
  have hc : ContinuousOn g (uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    exact ((slope_continuousAt E (h.nonzero ht)).sub
      ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul
        continuousAt_const)).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simp only [f, logPer_zero, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_mul,
    sub_zero] at he
  have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 3 := by positivity
  rw [← he, mul_comm, ← le_div_iff₀ hp]
  have hb (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖g t‖ ≤ 57624 * cubicCost E / ((n + 1 : ℕ) : ℝ) ^ 3 := by
    rw [uIoc_of_le zero_le_one] at ht
    rw [le_div_iff₀ hp, mul_comm]
    exact slope_quadratic hn h ⟨ht.1.le, ht.2⟩
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

end
end
end Sudoku
