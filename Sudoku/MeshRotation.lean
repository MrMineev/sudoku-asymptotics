module

public import Sudoku.BadLines
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Balancing a single line by a mesh rotation -/

namespace Sudoku
@[expose] public section
open Finset
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

theorem mesh_near [NeZero q] (hz : IsPrimitiveRoot ζ q) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ k : Fin q, ‖ζ ^ k.val - u‖ ≤ 8 / (q : ℝ) := by
  let d := 2 * Real.pi / (q : ℝ)
  have hq := NeZero.pos q
  have hd : 0 < d := by unfold d; positivity
  let n := ⌊u.arg / d⌋
  let t := d * n
  have h₁ : t ≤ u.arg := by
    rw [show t = (n : ℝ) * d by unfold t; ring]
    exact (le_div_iff₀ hd).mp (Int.floor_le _)
  have h₂ : u.arg ≤ t + d := by
    have h : u.arg / d < n + (1 : ℝ) := Int.lt_floor_add_one _
    unfold t
    linarith [(div_lt_iff₀ hd).mp h]
  have hp : Complex.exp (Complex.I * t) ^ q = 1 := by
    rw [← Complex.exp_nat_mul, show (q : ℂ) * (Complex.I * t) =
        n * (2 * Real.pi * Complex.I) by
      unfold t d
      push_cast
      field_simp
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Complex.exp_int_mul_two_pi_mul_I]
  obtain ⟨k, hk, he⟩ := hz.eq_pow_of_pow_eq_one hp
  refine ⟨⟨k,hk⟩, ?_⟩
  have hu' := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul, mul_comm] at hu'
  have hx : Complex.exp (Complex.I * t) - u =
      u * (Complex.exp (Complex.I * ((t - u.arg : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one]
    conv_rhs => lhs; lhs; rw [← hu']
    rw [← Complex.exp_add, Complex.ofReal_sub, show Complex.I * u.arg +
      Complex.I * (t - (u.arg : ℂ)) = Complex.I * t by ring]
  change ‖ζ ^ k - u‖ ≤ _
  rw [he, hx, norm_mul, hu, one_mul]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₁)]
  apply le_trans (b := d) (by linarith)
  exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)

theorem mesh_im [NeZero q] (hz : IsPrimitiveRoot ζ q) (hq : 16 * m ^ 2 ≤ q)
    {w : ℂ} (hw : ‖w‖ ≤ m) (h : ∀ k : Fin q, (w * ζ ^ k.val).re ≤ w.re) :
    |w.im| ≤ 1 := by
  let u := Complex.exp (-(w.arg * Complex.I))
  have hu : ‖u‖ = 1 := by
    unfold u; rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have he : w * u = (‖w‖ : ℂ) := by
    unfold u
    conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  obtain ⟨k, hk⟩ := mesh_near hz hu
  have ha := Complex.re_le_norm (w * (u - ζ ^ k.val))
  rw [norm_mul, norm_sub_rev, mul_sub, he, Complex.sub_re, Complex.ofReal_re] at ha
  have ht : ‖w‖ - w.re ≤ ‖w‖ * (8 / q) := by
    linarith [h k, mul_le_mul_of_nonneg_left hk (norm_nonneg w)]
  have hi : (‖w‖ - w.re) * (‖w‖ + w.re) = w.im ^ 2 := by
    have hs := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at hs
    linarith
  have hv : (‖w‖ - w.re) * (‖w‖ + w.re) ≤ ‖w‖ * (8 / q) * (2 * m) := by
    apply mul_le_mul ht _ (by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]) (by positivity)
    linarith [Complex.re_le_norm w]
  have hx : ‖w‖ * (8 / q) * (2 * m) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (8 : ℝ) / q))
      (by positivity : 0 ≤ 2 * (m : ℝ))).trans
    have hp : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    field_simp
    linarith only [show (16 : ℝ) * m ^ 2 ≤ q by exact_mod_cast hq]
  rw [hi] at hv
  nlinarith [sq_abs w.im]

end
end
end Sudoku
