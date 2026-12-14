module

public import Sudoku.ExceptionalPath
public import Sudoku.MeanFrobenius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A quadratic bound on the centred comparison ratio -/

namespace Sudoku
@[expose] public section
open Finset Set
noncomputable section
variable {m : ℕ} {z w v : Cell m → ℂ}

def energySum (v : Cell m → ℂ) := ∑ i, ∑ j, ‖v (i,j)‖ ^ 2

theorem energy_block (v : Cell m → ℂ) :
    Mean.squares (blockSquare v) = (m : ℝ)^4 * energySum v := by
  have hr (j) : ∑ i, ‖blockSquare v i j‖ ^ 2 =
      (m : ℝ)^2 * ∑ i, ‖v ((slotEquiv m j).1, i)‖ ^ 2 :=
    sum_slots fun i ↦ ‖v ((slotEquiv m j).1, i)‖ ^ 2
  rw [Mean.squares, sum_comm]
  simp_rw [hr]
  rw [← mul_sum, sum_slots (fun j ↦ ∑ i, ‖v (j,i)‖ ^ 2), energySum]
  ring

theorem ratio_variation (hm : 0 < m) (ha : Regular (permMatrix w) 3)
    (hb : Regular (blockSquare w) 3) (he : ∀ e, ‖w e - 1‖ ≤ ‖v e‖)
    (hs : ∀ i, ∑ j, v (i,j) = 0) :
    ‖ratioResponse w v‖ ≤ 151060480 * energySum v := by
  have h₁ := Mean.variation_bound hm ha (E := permMatrix v) (fun i j ↦ he (j,i)) hs
  rw [Mean.squares, sum_comm] at h₁
  have h₂ := Mean.variation_bound (by positivity) hb (E := blockSquare v)
    (fun i j ↦ he ((slotEquiv m j).1, (slotEquiv m i).1))
    (fun j ↦ (sum_slots (fun i ↦ v ((slotEquiv m j).1, i))).trans (by rw [hs, mul_zero]))
  rw [energy_block, Nat.cast_pow, ← pow_mul] at h₂
  have ht : ‖response (blockSquare w) (blockSquare v)‖ ≤ 75530240 * energySum v := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m : ℝ)^4)
    have hp : (m : ℝ)^4 ≤ (m : ℝ)^(3*2) :=
      pow_le_pow_right₀ (by exact_mod_cast hm) (by decide)
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      (h₂.trans_eq (by ring))
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact (add_le_add h₁ ht).trans_eq (by
    change 75530240 * energySum v + 75530240 * energySum v = _
    ring)

private theorem centered_segment (hc : CenteredAtOne z) (hn : ∀ e, ‖z e - 1‖ ≤ 3)
    (hl : LineBound (z - 1) (1 / 4096)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Regular (permMatrix (interpolate 1 z t)) 3 ∧
    Regular (blockSquare (interpolate 1 z t)) 3 ∧
    ∀ e, ‖interpolate 1 z t e - 1‖ ≤ ‖(z - 1) e‖ := by
  have he (e) : ‖interpolate 1 z t e - 1‖ ≤ ‖(z - 1) e‖ := by
    simp only [interpolate, Pi.one_apply, add_sub_cancel_right, Pi.sub_apply, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have h : CenteredAtOne (interpolate 1 z t) := by
    simp only [CenteredAtOne, interpolate, Pi.one_apply, add_sub_cancel_right, ← mul_sum,
      hc.1, hc.2, mul_zero, implies_true, and_self]
  have hb : LineBound (interpolate 1 z t - 1) (1 / 4096) :=
    ⟨fun i ↦ (sum_le_sum fun j _ ↦ he (i,j)).trans (hl.rows i),
     fun j ↦ (sum_le_sum fun i _ ↦ he (i,j)).trans (hl.cols j)⟩
  obtain ⟨a,b⟩ := regular_pair h (fun e ↦ (he e).trans (hn e)) hb
  exact ⟨a,b,he⟩

theorem centered_ratio (hm : 0 < m) (hc : CenteredAtOne z) (hn : ∀ e, ‖z e - 1‖ ≤ 3)
    (hl : LineBound (z - 1) (1 / 4096)) :
    ‖comparisonRatio z‖ ≤ Real.exp (151060480 * energySum (z - 1)) := by
  have hr := fun t ht ↦ centered_segment hc hn hl (t := t) ht
  have hp (t) (ht : t ∈ Icc (0 : ℝ) 1) : PoleFree (interpolate 1 z t) :=
    ⟨(hr t ht).1.nonzero, (hr t ht).2.1.nonzero⟩
  have hb : ‖logChange (interpolate 1 z) (z - 1) 1‖ ≤ 151060480 * energySum (z - 1) := by
    unfold logChange
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 151060480 * energySum (z - 1))
      ?_).trans (by simp)
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    obtain ⟨a,b,e⟩ := hr t ⟨ht.1.le,ht.2⟩
    exact ratio_variation hm a b e hc.1
  have he := ratio_eq_exp (interpolate_deriv 1 z) hp (right_mem_Icc.mpr zero_le_one)
  have h₀ : comparisonRatio (1 : Cell m → ℂ) = 1 := by
    simp [comparisonRatio, permMatrix, blockAverage, blockMatrix, Matrix.permanent,
      Fintype.card_perm, show m * m^2 = m^3 by ring, Nat.factorial_ne_zero]
  rw [show interpolate 1 z 1 = z by funext e; simp [interpolate],
    show interpolate 1 z 0 = 1 by funext e; simp [interpolate], h₀, one_mul] at he
  rw [he, Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hb)

end
end
end Sudoku
