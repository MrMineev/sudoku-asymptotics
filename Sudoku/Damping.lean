module

public import Sudoku.RectangleEnergy
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential damping for the permanent of a phase matrix

Use a fixed exponent throughout the induction. Averaged over all ordered
rectangles, cancellation pays for the energy lost by deleting the two
rows and columns. Hence some column pair works for the Laplace expansion.
-/

namespace Sudoku
@[expose] public section
open Finset
noncomputable section
variable {n : ℕ} {t : ℝ}

private def loss (A : Square ℂ (n + 2)) (i j : Fin (n + 2)) (k l : Fin (n + 1)) :=
  rectEnergy A - rectEnergy (minor (minor A i j) k l)

private theorem loss_total (A : Square ℂ (n + 2)) :
    (∑ i, ∑ j, ∑ k, ∑ l, loss A i j k l) ≤
      8 * ((n + 2 : ℕ) : ℝ) ^ 3 * rectEnergy A := by
  let m : ℝ := (n + 2 : ℕ)
  let p : ℝ := (n + 1 : ℕ)
  have hp : p ≤ m := by unfold p m; simp
  have hm : 0 ≤ m := by unfold m; positivity
  have h (i j) : (∑ k, ∑ l, loss A i j k l) ≤
      m ^ 2 * (rectEnergy A - rectEnergy (minor A i j)) + 4 * m * rectEnergy A := by
    have he (k l) : loss A i j k l = rectEnergy A - rectEnergy (minor A i j) +
        (rectEnergy (minor A i j) - rectEnergy (minor (minor A i j) k l)) := by unfold loss; ring
    simp only [he, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← sq]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2) (sub_nonneg.mpr (energy_minor _ _ _)))
      ((loss_sum _).trans (mul_le_mul (by unfold m; gcongr)
        (energy_minor _ _ _) (rectEnergy_nonneg _) (by positivity)))
  apply (sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ h i j).trans
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (loss_sum A) (sq_nonneg m)) _).trans
  exact le_of_eq (by unfold m; ring)

private def cost (t : ℝ) (A : Square ℂ (n + 2)) (i j : Fin (n + 2)) (k l : Fin (n + 1)) :=
  2 * t * loss A i j k l - defect A i (skip i k) j (skip j l) / 8

private theorem good_pair (A : Square ℂ (n + 2)) (ht : 0 ≤ t)
    (hs : t * ((n + 2 : ℕ) : ℝ) ^ 3 ≤ 1 / 128) :
    ∃ j l, (∑ i, ∑ k, cost t A i j k l) ≤ 0 := by
  have he : (∑ i, ∑ j, ∑ k, ∑ l, cost t A i j k l) ≤ 0 := by
    simp only [cost, div_eq_mul_inv, sum_sub_distrib, ← mul_sum, ← sum_mul, ← load_skip]
    rw [← rectEnergy]
    apply sub_nonpos.mpr
    apply (mul_le_mul_of_nonneg_left (loss_total A) (by positivity : 0 ≤ 2 * t)).trans
    linarith [mul_le_mul_of_nonneg_right hs (rectEnergy_nonneg A)]
  have hf (i j) : (∑ k, ∑ l, cost t A i j k l) = ∑ l, ∑ k, cost t A i j k l := sum_comm
  rw [sum_comm] at he
  simp_rw [hf] at he
  by_contra! h
  apply (not_lt_of_ge he)
  exact sum_pos (fun j _ ↦ by
    rw [sum_comm]; exact sum_pos (fun l _ ↦ h j l) univ_nonempty) univ_nonempty

private theorem exp_loss {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 4)
    (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) :
    (1 - x / 8) * Real.exp y ≤ 1 + (2 * y - x / 8) := by
  have hu : Real.exp y ≤ 1 + 2 * y := by
    apply (Real.exp_bound_div_one_sub_of_interval hy (by linarith)).trans
    rw [div_le_iff₀ (by linarith : 0 < 1 - y)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1 - x / 8)]

private theorem damp_step {A : Square ℂ (n + 2)} (ha : UnitPhase A) (ht : 0 ≤ t)
    (hs : t * ((n + 2 : ℕ) : ℝ) ^ 3 ≤ 1 / 128)
    (ih : ∀ B : Square ℂ n, UnitPhase B →
      ‖B.permanent‖ * Real.exp (t * rectEnergy B) ≤ n.factorial) :
    ‖A.permanent‖ * Real.exp (t * rectEnergy A) ≤ (n + 2).factorial := by
  obtain ⟨j,l,hjl⟩ := good_pair A ht hs
  have h (i k) :
      (1 - defect A i (skip i k) j (skip j l) / 8) *
        ‖(minor (minor A i j) k l).permanent‖ * Real.exp (t * rectEnergy A) ≤
      (1 + cost t A i j k l) * n.factorial := by
    let B := minor (minor A i j) k l
    let x := defect A i (skip i k) j (skip j l)
    let y := t * loss A i j k l
    have hx : 0 ≤ x := sq_nonneg _
    have hx' : x ≤ 4 := defect_le ha _ _ _ _
    have hy : 0 ≤ y := mul_nonneg ht (sub_nonneg.mpr
      ((energy_minor _ k l).trans (energy_minor A i j)))
    have hy' : y ≤ 1 / 2 := by
      have hp : ((n + 1 : ℕ) : ℝ) ^ 3 ≤ ((n + 2 : ℕ) : ℝ) ^ 3 := by gcongr; omega
      have hu : loss A i j k l ≤ 32 * ((n + 2 : ℕ) : ℝ) ^ 3 := by
        unfold loss
        linarith [loss_bound ha i j, loss_bound (ha.minor i j) k l]
      unfold y
      linarith [mul_le_mul_of_nonneg_left hu ht]
    have he : Real.exp (t * rectEnergy A) = Real.exp y * Real.exp (t * rectEnergy B) := by
      rw [← Real.exp_add]
      congr 1
      unfold y loss B
      ring
    rw [he]
    calc
      _ = (1 - x / 8) * Real.exp y * (‖B.permanent‖ * Real.exp (t * rectEnergy B)) := by
        unfold x B; ring
      _ ≤ (1 + (2 * y - x / 8)) * n.factorial :=
        mul_le_mul (exp_loss hx hx' hy hy') (ih B ((ha.minor _ _).minor _ _))
          (by positivity) ((mul_nonneg (by linarith) (Real.exp_pos _).le).trans
            (exp_loss hx hx' hy hy'))
      _ = _ := by unfold cost x y; ring
  apply (mul_le_mul_of_nonneg_right (swap_bound ha j l) (Real.exp_pos _).le).trans
  simp only [sum_mul]
  apply (sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ h i k).trans
  simp only [← sum_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (add_le_of_nonpos_right hjl) (Nat.cast_nonneg _)).trans
  exact le_of_eq (by ring)

theorem permanent_damping {A : Square ℂ n} (ha : UnitPhase A)
    (ht : 0 ≤ t) (hs : t * (n : ℝ) ^ 3 ≤ 1 / 128) :
    ‖A.permanent‖ * Real.exp (t * rectEnergy A) ≤ n.factorial := by
  induction n using Nat.twoStepInduction with
  | zero => simp [rectEnergy, Matrix.permanent_isEmpty]
  | one =>
    have he : rectEnergy A = 0 := by simp [rectEnergy, load, defect]
    rw [he]
    simp [Matrix.permanent, ha 0 0]
  | more n ih _ =>
    apply damp_step ha ht hs
    intro B hb
    apply ih hb
    exact le_trans (mul_le_mul_of_nonneg_left (by gcongr; omega) ht) hs

end
end
end Sudoku
