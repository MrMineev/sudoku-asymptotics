module

public import Sudoku.MeanFrobenius
public import Sudoku.ScaleProduct
public import Sudoku.ExceptionalSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The leading exponent in the intermediate Fourier region -/

namespace Sudoku
@[expose] public section
open Finset Real Scaling
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {δ : ℝ}

private theorem scaled_power (hm : 0 < m) {a b : Fin m → ℂ} (h : Scaled z δ a b)
    (hs : δ ≤ 1 / 45056) (hr : Regular (permMatrix (rescale z a b)) 3) :
    ‖(permMatrix z).permanent / (m.factorial : ℂ)‖ ^ (m ^ 2) ≤
      exp (75530240 * (∑ i, ∑ j, ‖rescale z a b (i,j) - 1‖ ^ 2) -
        (m : ℝ) ^ 2 * ((∑ i, log ‖a i‖) + ∑ j, log ‖b j‖)) := by
  obtain ⟨ha, hb⟩ := h.nonzero (by linarith)
  have hp := Mean.permanent_bound hm hr
  have he : Mean.squares (Mean.deviation (permMatrix (rescale z a b))) =
      ∑ i, ∑ j, ‖rescale z a b (i,j) - 1‖ ^ 2 := by
    rw [Mean.squares, sum_comm]; rfl
  rw [he, permanent_rescale, norm_mul, norm_mul] at hp
  have hu (f : Fin m → ℂ) (hf : ∀ i, f i ≠ 0) :
      ‖∏ i, f i‖ = exp (∑ i, log ‖f i‖) := by
    rw [norm_prod, exp_sum]
    exact prod_congr rfl fun i _ ↦ (exp_log (norm_pos_iff.mpr (hf i))).symm
  rw [hu a ha, hu b hb, mul_assoc, ← exp_add] at hp
  rw [exp_sub, le_div_iff₀ (exp_pos _), ← Nat.cast_pow, exp_nat_mul,
    ← mul_pow, norm_div, Complex.norm_natCast, div_mul_eq_mul_div]
  have hn : (0 : ℝ) < m.factorial := by positivity
  have hv := (div_le_iff₀ hn).mpr (hp.trans_eq (mul_comm _ _))
  apply (pow_le_pow_left₀ (by positivity) hv (m ^ 2)).trans
  rw [← exp_nat_mul, Nat.cast_pow, mul_div_cancel₀ _ (by positivity : (m : ℝ) ^ 2 ≠ 0)]

theorem phase_estimate (hm : 0 < m) (hs : δ ≤ 1 / 45056)
    (hl : LineBound (z - 1) δ) (hu : ∀ e, ‖z e‖ = 1) :
    ‖integrand z‖ ≤ exp (-(m : ℝ) * deficit z +
      302120960 * deficit z + 2416967688 * residual (z - 1)) := by
  have hd : 0 ≤ δ := by
    have h := (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hl.rows ⟨0, hm⟩)
    exact nonneg_of_mul_nonneg_right h (Nat.cast_pos.mpr hm)
  obtain ⟨a, b, h, hb⟩ := scale_lines_normalized hm hd (by linarith) hl
  have near (w : ℂ) (hw : ‖w - 1‖ ≤ 4 * δ) : ‖w‖ ≤ 5 / 4 := by
    have ht := norm_le_norm_sub_add w 1
    rw [norm_one] at ht
    linarith
  have he (e) : ‖rescale z a b e - 1‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [rescale, norm_mul, norm_mul, hu, one_mul, norm_one]
    linarith [mul_le_mul (near _ (h.left e.1)) (near _ (h.right e.2))
      (norm_nonneg _) (by norm_num)]
  have hr := (regular_pair ⟨h.rows, h.cols⟩ he (h.lineBound hs hl)).1
  simp only [integrand, norm_div, norm_prod, norm_pow, hu, one_pow, prod_const_one, div_one]
  rw [← norm_div]
  apply (scaled_power hm h hs hr).trans
  apply exp_le_exp.mpr
  linarith only [product_cost h hs hl hu hb, scaled_squares hm h hs hl hu hb]

end
end
end Sudoku
