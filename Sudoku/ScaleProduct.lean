module

public import Sudoku.ScaleEnergy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of removing the scaling factors in the permanent -/

namespace Sudoku.Scaling
@[expose] public section
open Finset Real
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {a b : Fin m → ℂ} {δ : ℝ}

def deficit (z : Cell m → ℂ) := ∑ i, ∑ j, (1 - (z (i,j)).re)

private theorem factor {a : ℂ} (ha : ‖a - 1‖ ≤ 1 / 2) :
    (a - 1).re ≤ log ‖a‖ + 2 * ‖a - 1‖ ^ 2 := by
  have ht := abs_norm_sub_norm_le a 1
  rw [norm_one] at ht
  have hp : 0 < ‖a‖ := by linarith [(abs_le.mp ht).1]
  have hu := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hu
  have hv : ‖a‖ - 1 ≤ 1 - ‖a‖⁻¹ + 2 * ‖a - 1‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add, mul_sub ‖a‖ 1, mul_inv_cancel₀ hp.ne']
    linarith only [hu, mul_le_mul_of_nonneg_right
      (show 1 / 2 ≤ ‖a‖ by linarith [(abs_le.mp ht).1]) (sq_nonneg ‖a - 1‖)]
  rw [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm a, one_sub_inv_le_log_of_pos hp]

private theorem entry {w a b : ℂ} (hw : ‖w‖ = 1) (ha : ‖a - 1‖ ≤ 1 / 2)
    (hb : ‖b - 1‖ ≤ 1 / 2) :
    (w * a * b - 1).re + (1 - w.re) ≤ log ‖a‖ + log ‖b‖ +
      ((w - 1) * ((a - 1) + (b - 1))).re + 3 * (‖a - 1‖ ^ 2 + ‖b - 1‖ ^ 2) := by
  have he : w * a * b - 1 = w - 1 + (a - 1) + (b - 1) +
      (w - 1) * ((a - 1) + (b - 1)) + w * (a - 1) * (b - 1) := by ring
  have ht := Complex.re_le_norm (w * (a - 1) * (b - 1))
  rw [norm_mul, norm_mul, hw, one_mul] at ht
  rw [he]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at *
  have hx := factor ha
  have hy := factor hb
  rw [Complex.sub_re, Complex.one_re] at hx hy
  linarith [sq_nonneg (‖a - 1‖ - ‖b - 1‖), sq_nonneg ‖a - 1‖, sq_nonneg ‖b - 1‖]

theorem product_cost (h : Scaled z δ a b) (hs : δ ≤ 1 / 45056)
    (hl : LineBound (z - 1) δ) (hu : ∀ e, ‖z e‖ = 1) (hb : ∑ j, (b j - 1) = 0) :
    m * deficit z ≤ (m : ℝ) ^ 2 * ((∑ i, log ‖a i‖) + ∑ j, log ‖b j‖) +
      8 * residual (z - 1) := by
  let x := a - 1
  let y := b - 1
  have hc (i j) : (rescale z a b (i,j) - 1).re + (1 - (z (i,j)).re) ≤
      log ‖a i‖ + log ‖b j‖ + ((z - 1) (i,j) * (x i + y j)).re +
      3 * (‖x i‖ ^ 2 + ‖y j‖ ^ 2) :=
    entry (hu (i,j)) ((h.left i).trans (by linarith)) ((h.right j).trans (by linarith))
  have ht := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ hc i j
  have hm := mass_sum x y
  simp only [sum_add_distrib] at ht
  simp only [← Complex.re_sum, h.rows, Complex.zero_re, sum_const_zero, zero_add, ← mul_sum,
    hm] at ht
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at ht
  have hp := pairing (z - 1) x y
  have hr := Complex.re_le_norm (∑ i, ∑ j, (z - 1) (i,j) * (x i + y j))
  have he : (m : ℝ) ^ 2 * mass x y ≤ 2 * residual (z - 1) := energy h hs hl hu hb
  have hn := Nat.cast_nonneg (α := ℝ) m
  have hu' : 0 ≤ residual (z - 1) :=
    add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  unfold deficit
  linarith only [he, hu', hp, mul_le_mul_of_nonneg_left ht hn, mul_le_mul_of_nonneg_left hr hn]

theorem phase_sq {w : ℂ} (hw : ‖w‖ = 1) : ‖w - 1‖ ^ 2 = 2 * (1 - w.re) := by
  have h := Complex.normSq_eq_norm_sq w
  rw [hw, Complex.normSq_apply] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.sub_im, Complex.one_im]
  linarith

private theorem square_entry {w a b : ℂ} (hw : ‖w‖ = 1) (hb : ‖b - 1‖ ≤ 1 / 2) :
    ‖w * a * b - 1‖ ^ 2 ≤ 4 * (1 - w.re) + 16 * (‖a - 1‖ ^ 2 + ‖b - 1‖ ^ 2) := by
  have hu : ‖b‖ ≤ 2 := by
    have ht := norm_le_norm_sub_add b 1
    rw [norm_one] at ht; linarith
  have ht : ‖w * a * b - 1‖ ≤ ‖w - 1‖ + (2 * ‖a - 1‖ + ‖b - 1‖) := by
    rw [show w * a * b - 1 = w - 1 + w * (b * (a - 1) + (b - 1)) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hw, one_mul]
    apply add_le_add le_rfl
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) le_rfl
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, phase_sq hw,
    sq_nonneg (‖w - 1‖ - (2 * ‖a - 1‖ + ‖b - 1‖)), sq_nonneg (2 * ‖a - 1‖ - ‖b - 1‖),
    sq_nonneg ‖b - 1‖]

theorem scaled_squares (hm : 0 < m) (h : Scaled z δ a b) (hs : δ ≤ 1 / 45056)
    (hl : LineBound (z - 1) δ) (hu : ∀ e, ‖z e‖ = 1) (hb : ∑ j, (b j - 1) = 0) :
    (∑ i, ∑ j, ‖rescale z a b (i,j) - 1‖ ^ 2) ≤
      4 * deficit z + 32 * residual (z - 1) := by
  apply (sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦
    square_entry (a := a i) (hu (i,j)) ((h.right j).trans (by linarith))).trans
  have ht := mass_sum (a - 1) (b - 1)
  simp only [Pi.sub_apply, Pi.one_apply, sum_add_distrib] at ht
  simp only [sum_add_distrib, ← mul_sum, ht, deficit]
  have hn : (m : ℝ) ≤ (m : ℝ) ^ 2 := le_self_pow₀ (by exact_mod_cast hm) (by decide)
  have hp : 0 ≤ mass (a - 1) (b - 1) :=
    add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith only [energy h hs hl hu hb, mul_le_mul_of_nonneg_right hn hp]

end
end
end Sudoku.Scaling
