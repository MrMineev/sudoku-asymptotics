module

public import Sudoku.Scaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Squared cost of balancing a phase matrix

Pair the balanced deviations with the conjugate scaling increments.
The normalization of the column factor makes the cross terms vanish.
-/

namespace Sudoku.Scaling
@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {a b : Fin m → ℂ} {δ : ℝ}

def mass (x y : Fin m → ℂ) := (∑ i, ‖x i‖ ^ 2) + ∑ j, ‖y j‖ ^ 2

def residual (u : Cell m → ℂ) :=
  (∑ i, ‖∑ j, u (i,j)‖ ^ 2) + ∑ j, ‖∑ i, u (i,j)‖ ^ 2

theorem split_sum {R : Type} [CommSemiring R] (u : Cell m → R) (x y : Fin m → R) :
    (∑ i, ∑ j, u (i,j) * (x i + y j)) =
      (∑ i, (∑ j, u (i,j)) * x i) + ∑ j, (∑ i, u (i,j)) * y j := by
  simp only [mul_add, sum_add_distrib, sum_mul]
  rw [sum_comm (f := fun i j ↦ u (i,j) * y j)]

theorem mass_sum (x y : Fin m → ℂ) :
    (∑ i, ∑ j, (‖x i‖ ^ 2 + ‖y j‖ ^ 2)) = m * mass x y := by
  simp only [mass, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, mul_add]

private theorem linear (u x : Fin m → ℂ) :
    m * ‖∑ i, u i * x i‖ ≤ (∑ i, ‖u i‖ ^ 2) + (m : ℝ) ^ 2 / 4 * ∑ i, ‖x i‖ ^ 2 := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg m)).trans
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [norm_mul]
  linarith only [sq_nonneg (‖u i‖ - m * ‖x i‖ / 2)]

theorem pairing (u : Cell m → ℂ) (x y : Fin m → ℂ) :
    m * ‖∑ i, ∑ j, u (i,j) * (x i + y j)‖ ≤
      residual u + (m : ℝ) ^ 2 / 4 * mass x y := by
  rw [split_sum]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg m)).trans
  rw [mul_add]
  apply (add_le_add (linear (fun i ↦ ∑ j, u (i,j)) x)
    (linear (fun j ↦ ∑ i, u (i,j)) y)).trans_eq
  unfold mass residual
  ring

private theorem cell (w x y : ℂ) (hw : ‖w‖ = 1)
    (hx : ‖x‖ ≤ 1 / 100) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 + (x * conj y + y * conj x).re ≤
      ((w * (1+x) * (1+y) - 1) * (conj x + conj y)).re -
      ((w - 1) * (conj x + conj y)).re +
      (2 * ‖w - 1‖ + 1 / 50) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  let d := (w - 1) * (x + y) + w * x * y
  have hd : ‖d‖ ≤ (‖w - 1‖ + 1 / 100) * (‖x‖ + ‖y‖) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_mul, hw, one_mul]
    linarith only [mul_le_mul_of_nonneg_left (norm_add_le x y) (norm_nonneg (w-1)),
      mul_le_mul_of_nonneg_right hx (norm_nonneg y), norm_nonneg x]
  have ht : (-(d * (conj x + conj y))).re ≤
      (2 * ‖w - 1‖ + 1 / 50) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    apply (Complex.re_le_norm _).trans
    rw [norm_neg, norm_mul, ← map_add, Complex.norm_conj]
    apply (mul_le_mul hd (norm_add_le x y) (norm_nonneg _) (by positivity)).trans
    linarith only [mul_nonneg (by positivity : 0 ≤ ‖w - 1‖ + 1 / 100)
      (sq_nonneg (‖x‖ - ‖y‖))]
  have he : -(d * (conj x + conj y)) =
      x * conj x + y * conj y + (x * conj y + y * conj x) -
      (w * (1+x) * (1+y) - 1) * (conj x + conj y) + (w-1) * (conj x + conj y) := by
    unfold d; ring
  rw [he, Complex.add_re, Complex.sub_re, Complex.add_re, Complex.add_re,
    Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at ht
  linarith only [ht]

private theorem loss (h : LineBound (z - 1) δ) (hs : δ ≤ 1 / 100)
    (x y : Fin m → ℂ) :
    (∑ i, ∑ j, (2 * ‖z (i,j) - 1‖ + 1 / 50) * (‖x i‖ ^ 2 + ‖y j‖ ^ 2)) ≤
      m / 4 * mass x y := by
  let f (e : Cell m) := 2 * ‖z e - 1‖ + 1 / 50
  have hl (p : Fin m → Cell m) (hp : ∑ i, ‖(z - 1) (p i)‖ ≤ m * δ) :
      ∑ i, f (p i) ≤ m / 4 := by
    simp only [f, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Pi.sub_apply, Pi.one_apply] at hp
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]
  rw [split_sum f (fun i ↦ ‖x i‖ ^ 2) (fun j ↦ ‖y j‖ ^ 2), mass, mul_add, mul_sum, mul_sum]
  exact add_le_add
    (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hl (fun j ↦ (i,j)) (h.rows i)) (sq_nonneg _))
    (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hl (fun i ↦ (i,j)) (h.cols j)) (sq_nonneg _))

theorem energy (h : Scaled z δ a b) (hs : δ ≤ 1 / 45056)
    (hl : LineBound (z - 1) δ) (hu : ∀ e, ‖z e‖ = 1) (hb : ∑ j, (b j - 1) = 0) :
    (m : ℝ) ^ 2 * mass (a - 1) (b - 1) ≤ 2 * residual (z - 1) := by
  let x := a - 1
  let y := b - 1
  let X := fun i ↦ conj (x i)
  let Y := fun j ↦ conj (y j)
  have he : ∑ i, ∑ j, (x i * Y j + y j * X i).re = 0 := by
    have hy : ∑ j, y j = 0 := hb
    simp only [Y, ← Complex.re_sum, sum_add_distrib, ← mul_sum, ← sum_mul, ← map_sum,
      hy, map_zero, mul_zero, zero_mul, add_zero, sum_const_zero, Complex.zero_re]
  have hv : ∑ i, ∑ j, ((rescale z a b - 1) (i,j) * (X i + Y j)).re = 0 := by
    simp only [← Complex.re_sum, split_sum (rescale z a b - 1) X Y]
    simp only [Pi.sub_apply, Pi.one_apply, h.rows, h.cols, zero_mul, sum_const_zero,
      add_zero, Complex.zero_re]
  have hc (i j) : ‖x i‖ ^ 2 + ‖y j‖ ^ 2 + (x i * Y j + y j * X i).re ≤
      ((rescale z a b - 1) (i,j) * (X i + Y j)).re -
      ((z - 1) (i,j) * (X i + Y j)).re +
      (2 * ‖z (i,j) - 1‖ + 1 / 50) * (‖x i‖ ^ 2 + ‖y j‖ ^ 2) := by
    have hx : ‖x i‖ ≤ 1 / 100 := (h.left i).trans (by linarith)
    simpa only [rescale, x, y, X, Y, Pi.sub_apply, Pi.one_apply, add_sub_cancel] using
      cell _ (x i) (y j) (hu (i,j)) hx
  have ht := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ hc i j
  simp only [sum_add_distrib, sum_sub_distrib, he, hv] at ht
  have hm := mass_sum x y
  simp only [sum_add_distrib] at hm
  rw [hm] at ht
  simp_rw [← Complex.re_sum] at ht
  have hp := pairing (z - 1) X Y
  have hm' : mass X Y = mass x y := by simp [mass, X, Y]
  rw [hm'] at hp
  have hr := Complex.re_le_norm (-(∑ i, ∑ j, (z - 1) (i,j) * (X i + Y j)))
  rw [Complex.neg_re, norm_neg] at hr
  have hn := Nat.cast_nonneg (α := ℝ) m
  change (m : ℝ) ^ 2 * mass x y ≤ _
  linarith only [hp, mul_le_mul_of_nonneg_left ht hn, mul_le_mul_of_nonneg_left hr hn,
    mul_le_mul_of_nonneg_left (loss hl (by linarith) x y) hn]

end
end
end Sudoku.Scaling
