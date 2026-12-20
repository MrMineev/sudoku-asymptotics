module

public import Sudoku.PhaseEstimate
import Mathlib.Tactic.Linarith

/-! # Charging large real residuals to the lines on which they occur -/

namespace Sudoku
@[expose] public section
open Finset Real Scaling
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {s δ : ℝ}

abbrev Line (m : ℕ) := Fin m ⊕ Fin m

def line : Line m → Fin m → Cell m
  | .inl i => fun j ↦ (i,j)
  | .inr j => fun i ↦ (i,j)

theorem LineBound.line_le {u : Cell m → ℂ} (h : LineBound u δ) (l : Line m) :
    ∑ j, ‖u (line l j)‖ ≤ m * δ := by
  cases l with
  | inl i => exact h.rows i
  | inr j => exact h.cols j

def lineCost (z : Cell m → ℂ) (l : Line m) := ∑ j, (1 - (z (line l j)).re)

def badLines (z : Cell m → ℂ) := univ.filter fun l ↦ 9 ≤ lineCost z l

def BalancedPhase (z : Cell m → ℂ) (s : ℝ) :=
  ∀ l : Line m, |∑ j, (z (line l j)).im| ≤ s

theorem lineCost_nonneg (hu : ∀ e, ‖z e‖ = 1) (l : Line m) : 0 ≤ lineCost z l :=
  sum_nonneg fun _ _ ↦ sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hu _))

theorem lineCost_le (hl : LineBound (z - 1) δ) (l : Line m) : lineCost z l ≤ m * δ := by
  apply le_trans _ (hl.line_le l)
  apply sum_le_sum
  intro j _
  simpa only [Pi.sub_apply, Pi.one_apply, Complex.sub_re, Complex.one_re, norm_sub_rev (1 : ℂ)]
    using Complex.re_le_norm (1 - z (line l j))

private theorem residual_line (hs : 1 ≤ s) (hd : δ ≤ 1 / 10000000000)
    (hl : LineBound (z - 1) δ) (hu : ∀ e, ‖z e‖ = 1) (hb : BalancedPhase z s)
    (l : Line m) :
    2416967688 * ‖∑ j, (z - 1) (line l j)‖ ^ 2 ≤ 200000000000 * s ^ 2 +
      m / 4 * (if 9 ≤ lineCost z l then lineCost z l else 0) := by
  have hr : (∑ j, (z - 1) (line l j)).re = -lineCost z l := by
    simp only [Complex.re_sum, Pi.sub_apply, Pi.one_apply, Complex.sub_re, Complex.one_re,
      lineCost, ← sum_neg_distrib, neg_sub]
  have hi : |(∑ j, (z - 1) (line l j)).im| ≤ s := by
    simpa only [Complex.im_sum, Pi.sub_apply, Pi.one_apply, Complex.sub_im, Complex.one_im,
      sub_zero] using hb l
  have ht := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at ht
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr]
  have hp := lineCost_nonneg hu l
  have h1 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  split
  · have hv := (lineCost_le hl l).trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
    linarith only [ht, h1, mul_le_mul_of_nonneg_right hv hp,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp]
  · next h =>
    linarith only [ht, h1, pow_le_pow_left₀ hp (le_of_not_ge h) 2]

/-- Pointwise intermediate estimate. Only cells on lines of cost at least
nine suffer a loss in the leading coefficient of the exponent. -/
theorem intermediate_bound (hm : 0 < m) (hs : 1 ≤ s) (hd : δ ≤ 1 / 10000000000)
    (hl : LineBound (z - 1) δ) (hu : ∀ e, ‖z e‖ = 1) (hb : BalancedPhase z s) :
    ‖integrand z‖ ≤ exp (-((m : ℝ) - 302120960) * deficit z +
      400000000000 * s ^ 2 * m + m / 4 * ∑ l ∈ badLines z, lineCost z l) := by
  apply (phase_estimate hm (by linarith : δ ≤ 1 / 45056) hl hu).trans
  apply exp_le_exp.mpr
  have ht := sum_le_sum (s := univ) fun l _ ↦ residual_line hs hd hl hu hb l
  rw [← mul_sum, sum_add_distrib, sum_const, ← mul_sum, ← sum_filter, card_univ,
    nsmul_eq_mul, Fintype.sum_sum_type] at ht
  simp only [Line, line, Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at ht
  unfold Scaling.residual badLines
  linarith only [ht]

end
end
end Sudoku
