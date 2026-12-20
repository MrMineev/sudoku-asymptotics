module

public import Sudoku.RatioCharge
public import Sudoku.PoissonDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing many raw outliers from the comparison average

The remaining region tests the cells themselves, with no choice of gauge.
The product of one-cell weights is not gauge invariant.
-/

namespace Sudoku.Mesh
@[expose] public section
open Real Finset Filter Scaling
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ} {z : Cell m → ℂ}

def rawRegion (m : ℕ) : Set (Cell m → ℂ) := (outliers (radius m) (cutoff m))ᶜ

def rawPeak (m : ℕ) := productAverage
  (Complex.exp (2 * Real.pi * Complex.I / ((m^4 : ℕ) : ℂ))) (m^4)
  ((rawRegion m).indicator comparisonRatio)

def difference (z : Cell m → ℂ) :=
  (comparisonSet m).indicator comparisonRatio z - (rawRegion m).indicator comparisonRatio z

private theorem tilted_ratio (hu : ∀ e, ‖z e‖ = 1)
    (hr : ∀ z ∈ comparisonSet m, (∀ e, ‖z e‖ = 1) →
      ‖comparisonRatio z‖ ≤ exp (400000000000 * m + m / 4 * bill z)) :
    ‖difference z‖ * (∏ e, kernel m (z e)) ≤
      exp (400000000000 * m - cutoff m * tilt m (radius m)) *
        weight (badLines z) (radius m) z := by
  have hn : 0 ≤ weight (badLines z) (radius m) z :=
    prod_nonneg fun _ _ ↦ (exp_pos _).le
  by_cases h : z ∈ rawRegion m
  · have hc : z ∈ comparisonSet m := by
      refine ⟨1,1,fun _ ↦ one_ne_zero,fun _ ↦ one_ne_zero,?_⟩
      rw [show rescale z 1 1 = z by funext e; simp [rescale]]
      exact ⟨hu,h⟩
    simp only [difference, Set.indicator_of_mem hc, Set.indicator_of_mem h, sub_self,
      norm_zero, zero_mul]
    positivity
  rw [difference, Set.indicator_of_notMem h, sub_zero]
  by_cases hc : z ∈ comparisonSet m
  · rw [Set.indicator_of_mem hc]
    apply (mul_le_mul_of_nonneg_right (hr z hc hu)
      (prod_nonneg fun _ _ ↦ (exp_pos _).le)).trans
    have ho : z ∈ outliers (radius m) (cutoff m) := not_not.mp h
    have ht : cutoff m * tilt m (radius m) ≤
        ∑ e, if radius m ≤ ‖z e - 1‖ then tilt m (radius m) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ho) (by unfold tilt; positivity)
    have hs : 0 ≤ ∑ e, (1 - (z e).re) :=
      sum_nonneg fun e _ ↦ sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hu e))
    unfold weight bill
    rw [← exp_sum, ← exp_sum, ← exp_add, ← exp_add, exp_le_exp]
    simp only [exponent, sum_add_distrib, ← mul_sum]
    linarith only [hs,ht,charge z]
  rw [Set.indicator_of_notMem hc, norm_zero, zero_mul]
  positivity

private theorem tilted_product (hm : 10 ≤ m) (hu : ∀ e, ‖z e‖ = 1)
    (hr : ∀ z ∈ comparisonSet m, (∀ e, ‖z e‖ = 1) →
      ‖comparisonRatio z‖ ≤ exp (400000000000 * m + m / 4 * bill z)) :
    ‖difference z * ∏ e, poissonWeight m (z e)‖ ≤
      ((exp (1 / m) / mass m)^(m^2) *
        exp (400000000000 * m - cutoff m * tilt m (radius m))) *
        ∑ B : Finset (Line m), weight B (radius m) z := by
  have hp := mass_pos (show 0 < m by omega)
  have hb := single_le_sum (f := fun B ↦ weight B (radius m) z)
    (fun _ _ ↦ prod_nonneg fun _ _ ↦ (exp_pos _).le) (mem_univ (badLines z))
  rw [norm_mul, norm_prod]
  apply (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun e _ ↦ poisson_decay hm (hu e))) (norm_nonneg _)).trans
  rw [prod_mul_distrib, prod_const, card_univ, show Fintype.card (Cell m) = m^2 by
    simp [Cell,sq], mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((tilted_ratio hu hr).trans
    (mul_le_mul_of_nonneg_left hb (exp_pos _).le)) (by positivity)

theorem absolute_difference [NeZero q] (hm : 20000000000 ≤ m) (hz : IsPrimitiveRoot ζ q)
    (hq : 4*m < q) (ht : log m + 1 ≤ tilt m (radius m))
    (hr : ∀ z ∈ comparisonSet m, (∀ e, ‖z e‖ = 1) →
      ‖comparisonRatio z‖ ≤ exp (400000000000 * m + m / 4 * bill z)) :
    (∑ k : Cell m → Fin q, ‖difference (phase ζ k) * ∏ e, poissonWeight m (phase ζ k e)‖) /
      (q:ℝ)^(m^2) ≤
      exp ((401000000000 + 2 * log q) * m - cutoff m * tilt m (radius m)) := by
  have hm' : 0 < m := by omega
  have hp := mass_pos hm'
  have hq' := NeZero.pos q
  have hl := log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq')
  have hu (k : Cell m → Fin q) (e) : ‖phase ζ k e‖ = 1 := by
    simp [phase, hz.norm'_eq_one (NeZero.ne q)]
  have hc := pow_le_pow_left₀ (cost_nonneg ζ q m (radius m))
    (cost_bound hz hm hq ht) (m^2)
  have ha := sum_le_sum (s := univ) fun B _ ↦ (weight_sum hz hm
    (show 0 ≤ radius m by unfold radius growth; positivity) B).trans hc
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Nat.cast_pow] at ha
  simp only [Line, Fintype.card_sum, Fintype.card_fin, Nat.cast_ofNat, pow_add, ← mul_pow] at ha
  norm_num only [show (2 : ℝ)*2 = 4 by norm_num] at ha
  rw [div_le_iff₀ (by positivity)]
  apply (sum_le_sum fun k _ ↦ tilted_product (by omega) (hu k) hr).trans
  rw [← mul_sum, sum_comm]
  apply (mul_le_mul_of_nonneg_left ha (by positivity)).trans
  have he : exp (400000000000 * m - cutoff m * tilt m (radius m)) * 4^m *
      exp (1 / m)^(m^2) * exp (700000001 / m)^(m^2) ≤
      exp ((401000000000 + 2 * log q) * m - cutoff m * tilt m (radius m)) := by
    rw [show (4 : ℝ)^m = exp (m * log 4) by rw [exp_nat_mul, exp_log (by norm_num)],
      ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp,
      Nat.cast_pow, show (m : ℝ)^2 * (1 / m) = m by field_simp,
      show (m : ℝ)^2 * (700000001 / m) = 700000001 * m by field_simp]
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
      (Nat.cast_nonneg (α := ℝ) m), mul_nonneg hl (Nat.cast_nonneg (α := ℝ) m)]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
  rw [div_pow, mul_pow (q : ℝ), mul_pow (mass m)]
  exact le_of_eq (by field_simp)

theorem raw_error : ∀ᶠ m : ℕ in atTop, ‖peak m - rawPeak m‖ ≤
    exp (-(m : ℝ) * growth m / 256) := by
  filter_upwards [ratio_bill,growth_large,eventually_ge_atTop 20000000000]
    with m hr hg hm
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have ht : log m + 1 ≤ tilt m (radius m) := by
    rw [cutoff_tilt hm']
    nlinarith [hg.1,hg.2]
  have hq : 4*m < m^4 := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right hm' (by decide : 2 ≤ 4))
    nlinarith
  rw [peak_product (by omega), rawPeak, productAverage, productAverage, ← sub_div,
    ← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [norm_div,norm_pow,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  exact (absolute_difference hm (Complex.isPrimitiveRoot_exp _ (by positivity)) hq ht hr).trans
    (exp_le_exp.mpr (cutoff_gain hm' hg.1 hg.2))

end
end
end Sudoku.Mesh
