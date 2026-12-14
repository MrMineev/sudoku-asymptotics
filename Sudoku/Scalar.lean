module

public import Sudoku.CosinePower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing exponential and binomial weights twice

At exponent `n` the difference costs `16/n` times the exponential
weight at half the exponent. A second comparison leaves a uniform
error of order `1/n²`, small enough even after summing over the mesh.
-/

namespace Sudoku.Mesh
@[expose] public section
open Real Finset
noncomputable section
variable {n q : ℕ} {ζ : ℂ}

private theorem small_loss {x : ℝ} (hx : 0 ≤ x) (hn : 0 < n) :
    n * x ^ 2 * exp (-(n : ℝ) * x) ≤ 16 / n * exp (-((n : ℝ) / 2) * x) := by
  have h : ((n : ℝ) * x / 4) ^ 2 ≤ exp ((n : ℝ) * x / 2) := by
    have ht : (n : ℝ) * x / 4 ≤ exp ((n : ℝ) * x / 4) := by
      linarith [add_one_le_exp ((n : ℝ) * x / 4)]
    apply (pow_le_pow_left₀ (by positivity) ht 2).trans_eq
    rw [sq, ← exp_add]; congr 1; ring
  rw [show -((n : ℝ) / 2) * x = n * x / 2 + -(n : ℝ) * x by ring,
    exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  field_simp
  linarith only [h]

private theorem compare {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hn : 0 < n) :
    exp (-(n : ℝ) * x) ≤ (1-x)^n + 16 / n * exp (-((n : ℝ) / 2) * x) := by
  have h : 1 - n * x ^ 2 ≤ ((1 - x) * exp x) ^ n := by
    have he : 1 + -(x ^ 2) ≤ (1 - x) * exp x := by
      linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp x) (sub_nonneg.mpr hu)]
    have hp : 0 ≤ 1 + -(x ^ 2) := by nlinarith
    apply le_trans _ (pow_le_pow_left₀ hp he n)
    have ht := one_add_mul_le_pow (show -2 ≤ -(x ^ 2) by linarith) n
    linarith
  rw [mul_pow, ← exp_nat_mul, ← div_le_iff₀ (exp_pos _), div_eq_mul_inv,
    ← exp_neg, ← neg_mul, sub_mul, one_mul] at h
  linarith only [h, small_loss hx hn]

theorem kernel_binomial (hn : 0 < n) {w : ℂ} (hu : ‖w‖ = 1) :
    kernel n w ≤ half w ^ (2*n) + 8 / n * (half w ^ n + 16 / n) := by
  let x := (1 - w.re) / 2
  have hx : 0 ≤ x := by unfold x; linarith [Complex.re_le_norm w]
  have hy : x ≤ 1 := by unfold x; linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have ha := compare hx hy (show 0 < 2*n by omega)
  have hb := compare hx hy hn
  have hs : exp (-((n : ℝ) / 2) * x) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx)
  have hc := hb.trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hs))
  rw [Nat.cast_mul, Nat.cast_ofNat, show 2 * (n : ℝ) / 2 = n by ring,
    show (16 : ℝ) / (2 * n) = 8 / n by ring,
    show -(2 * (n : ℝ)) * x = -(n : ℝ) * (1 - w.re) by unfold x; ring] at ha
  have he : 1 - x = half w := by unfold x half; ring
  rw [he] at ha hc
  exact ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity)))

theorem scalar_bound [NeZero q] (hz : IsPrimitiveRoot ζ q) (hn : 0 < n) (hq : 4*n < q)
    {r : ℝ} (hr : (n : ℝ) ≤ r) :
    scalar ζ q r ≤ q * (middle (2*n) + 8 / n * (middle n + 16 / n)) := by
  have h (j : Fin q) : kernel r (ζ ^ j.val) ≤ half (ζ ^ j.val) ^ (2*n) +
      8 / n * (half (ζ ^ j.val) ^ n + 16 / n) := by
    have hu : ‖ζ ^ j.val‖ = 1 := by rw [norm_pow, hz.norm'_eq_one (NeZero.ne q), one_pow]
    apply le_trans _ (kernel_binomial hn hu)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr)
      (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq hu)))
  apply (sum_le_sum (s := univ) fun j _ ↦ h j).trans_eq
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, half_sum hz (by omega : 2*(2*n) < q),
    half_sum hz (by omega : 2*n < q)]
  ring

end
end
end Sudoku.Mesh
