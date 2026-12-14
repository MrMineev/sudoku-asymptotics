module

public import Sudoku.GaugeCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential tilt for outliers

Increasing the charge on a bad line from `m/4` to `3m/8` pays one
unit per incident cell. This compensates for the broader scalar weight
there. A second tilt counts outliers without listing their locations.
-/

namespace Sudoku.Mesh
@[expose] public section
open Real Finset Scaling
noncomputable section
variable {m K : ℕ} {ρ : ℝ} {z : Cell m → ℂ}

def outliers (ρ : ℝ) (K : ℕ) : Set (Cell m → ℂ) :=
  {z | K ≤ (univ.filter fun e ↦ ρ ≤ ‖z e - 1‖).card}

def hit (B : Finset (Line m)) (l : Line m) : ℝ := if l ∈ B then 1 else 0

def hits (B : Finset (Line m)) (e : Cell m) := hit B (.inl e.1) + hit B (.inr e.2)

def tilt (m : ℕ) (ρ : ℝ) := (m : ℝ) * ρ ^ 2 / 128

def exponent (m : ℕ) (ρ n : ℝ) (w : ℂ) :=
  -((m : ℝ) - 302120960) * (1 - w.re) +
    (3 * m / 8 * (1 - w.re) - 1) * n +
    (if ρ ≤ ‖w - 1‖ then tilt m ρ else 0)

def weight (B : Finset (Line m)) (ρ : ℝ) (z : Cell m → ℂ) :=
  ∏ e, exp (exponent m ρ (hits B e) (z e))

theorem charge_identity (B : Finset (Line m)) (f : Cell m → ℝ) :
    (∑ e, f e * hits B e) = ∑ l ∈ B, ∑ j, f (line l j) := by
  have he : (∑ l ∈ B, ∑ j, f (line l j)) =
      ∑ l, (∑ j, f (line l j)) * hit B l := by
    simp [hit]
  rw [he, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hits, line, mul_add, sum_add_distrib, sum_mul]
  rw [sum_comm (f := fun i j ↦ f (i,j) * hit B (.inr j))]

theorem charge (z : Cell m → ℂ) :
    m / 4 * (∑ l ∈ badLines z, lineCost z l) ≤
      ∑ e, (3 * m / 8 * (1 - (z e).re) - 1) * hits (badLines z) e := by
  rw [charge_identity (badLines z) (fun e ↦ 3 * m / 8 * (1 - (z e).re) - 1), mul_sum]
  apply sum_le_sum
  intro l hl
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← lineCost]
  have hh : 9 ≤ lineCost z l := (mem_filter.mp hl).2
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]

theorem tilted (hm : 0 < m) (hu : ∀ e, ‖z e‖ = 1) (hg : z ∈ good m)
    (ho : z ∈ outliers ρ K) :
    ‖integrand z‖ ≤ exp (400000000000 * m - K * tilt m ρ) * weight (badLines z) ρ z := by
  apply (intermediate_bound hm le_rfl le_rfl hg.1 hu hg.2).trans
  rw [weight, ← exp_sum, ← exp_add]
  apply exp_le_exp.mpr
  have ht : K * tilt m ρ ≤ ∑ e, if ρ ≤ ‖z e - 1‖ then tilt m ρ else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ho) (by unfold tilt; positivity)
  simp only [exponent, sum_add_distrib]
  rw [← mul_sum, Fintype.sum_prod_type (fun e ↦ 1 - (z e).re), ← deficit]
  linarith only [ht, charge z]

theorem hits_cases (B : Finset (Line m)) (e : Cell m) :
    hits B e = 0 ∨ 1 ≤ hits B e ∧ hits B e ≤ 2 := by
  unfold hits hit
  split <;> split <;> norm_num

def kernel (r : ℝ) (w : ℂ) := exp (-r * (1 - w.re))

private theorem slack (hm : 20000000000 ≤ m) {w : ℂ} (hu : ‖w‖ = 1)
    {n : ℝ} (hn : n ≤ 2) :
    -((m : ℝ) - 302120960) * (1 - w.re) + 3 * m / 8 * (1 - w.re) * n ≤
      -((m : ℝ) / 5) * (1 - w.re) - m / 32 * (1 - w.re) := by
  have hx : 0 ≤ 1 - w.re := sub_nonneg.mpr ((Complex.re_le_norm w).trans_eq hu)
  have hm' : (20000000000 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_right hm' hx, hx,
    mul_le_mul_of_nonneg_left hn (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hx)]

theorem cell_bound (hm : 20000000000 ≤ m) (hr : 0 ≤ ρ)
    {w : ℂ} (hu : ‖w‖ = 1) {n : ℝ} (hn : n = 0 ∨ 1 ≤ n ∧ n ≤ 2) :
    exp (exponent m ρ n w) ≤
      (if n = 0 then kernel (m - 302120960) w else exp (-1) * kernel (m / 5) w) +
      exp (-tilt m ρ) * kernel (m / 5) w := by
  have h0 : 0 ≤ n := by rcases hn with h | h <;> linarith
  have h2 : n ≤ 2 := by rcases hn with h | h <;> linarith
  have hx : 0 ≤ 1 - w.re := sub_nonneg.mpr ((Complex.re_le_norm w).trans_eq hu)
  have hs := slack hm hu h2
  unfold exponent kernel
  split
  · next h =>
    apply le_add_of_nonneg_of_le (by split <;> positivity)
    rw [← exp_add, exp_le_exp]
    have ht := pow_le_pow_left₀ hr h 2
    rw [phase_sq hu] at ht
    unfold tilt
    linarith only [hs, h0, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hx]
  · apply le_add_of_le_of_nonneg _ (by positivity)
    split
    · next h => simp [h]
    · next h =>
      rw [← exp_add, exp_le_exp]
      linarith only [hs, (hn.resolve_left h).1, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hx]

end
end
end Sudoku.Mesh
