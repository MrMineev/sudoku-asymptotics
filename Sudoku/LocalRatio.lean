module

public import Sudoku.Submatrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Entry-sensitive comparison of first minors

The reference minor deletes row zero. Its choice will be optimized separately
for each column before summing the logarithmic derivative.
-/

namespace Sudoku
@[expose] public section
open Finset Matrix
noncomputable section
variable {n : ℕ}

private theorem second_ratio {A : Square ℂ (n + 1)} {D κ : ℝ}
    (ha : Controlled A (1 / 20) D) (hκ : 5 * (D + 1 / 20) + 3 / 10 ≤ κ)
    (j i : Fin (n + 1)) :
    ‖minorRatio A j i - 1‖ ≤ κ / ((n : ℝ) + 2) := by
  have hD := (norm_nonneg _).trans (ha.rows i)
  have h : (n : ℝ) * ‖minorRatio A j i - 1‖ ≤ 5 * (D + 1 / 20) := by
    obtain rfl | hi := eq_or_ne i 0
    · rw [minorRatio, div_self (permanent_ne_zero (ha.near.minor 0 j) le_rfl),
        sub_self, norm_zero, mul_zero]
      positivity
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact controlled_row (ha.minor 0 j) (ha.minor r.succ j) le_rfl (by linarith) r
      (fun a b hne ↦ (minor_row_eq A r j hne b).symm)
  rw [le_div_iff₀ (by positivity)]
  linarith [minor_flatness ha.near le_rfl j i]

private theorem weighted_local {a b z : Fin n → ℂ} {κ : ℝ} (hn : 0 < n)
    (ha : ∀ i, ‖a i - 1‖ ≤ 1 / 20) (hz : ∀ i, ‖z i - 1‖ ≤ 3 * (1 / 20))
    (hk : ∀ i, ‖z i - 1‖ ≤ κ) :
    ((n : ℝ) + 1) * ‖(∑ i, b i * z i) / (∑ i, a i * z i) - 1‖ ≤
      3 * (‖∑ i, (b i - a i)‖ + κ * ∑ i, ‖b i - a i‖) := by
  have hl := weighted_lower le_rfl ha hz
  have hp : 0 < ‖∑ i, a i * z i‖ := lt_of_lt_of_le (by positivity) hl
  have ht : (n : ℝ) + 1 ≤ 3 * ‖∑ i, a i * z i‖ := by
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have he : ‖∑ i, (b i - a i) * (z i - 1)‖ ≤ κ * ∑ i, ‖b i - a i‖ := by
    rw [mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hk i) (norm_nonneg _)
  simp only [mul_sub, mul_one, sub_mul, sum_sub_distrib] at he
  rw [div_sub_one (norm_pos_iff.mp hp), norm_div, ← mul_div_assoc, div_le_iff₀ hp,
    sum_sub_distrib]
  have hu := (norm_le_norm_sub_add _ _).trans (add_le_add_left he _)
  rw [add_comm] at hu
  apply (mul_le_mul ht hu (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem local_column_of_residual {A B : Square ℂ n} {D κ : ℝ}
    (ha : Controlled A (1 / 20) D) (hκ : 5 * (D + 1 / 20) + 3 / 10 ≤ κ)
    (j : Fin n) (h : ∀ r c, c ≠ j → A r c = B r c) :
    ((n : ℝ) + 1) * ‖B.permanent / A.permanent - 1‖ ≤
      3 * (‖∑ i, (B i j - A i j)‖ + κ / ((n : ℝ) + 1) * ∑ i, ‖B i j - A i j‖) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    have ht := weighted_local (b := fun i ↦ B i j) (Nat.succ_pos n)
      (fun i ↦ ha.near i j) (minor_flatness ha.near le_rfl j) (second_ratio ha hκ j)
    rw [normalized_expansion (A := A) (B := A) (j := j) (fun _ _ _ ↦ rfl),
      normalized_expansion h, div_div_div_cancel_right₀
        (permanent_ne_zero (ha.near.minor 0 j) le_rfl)] at ht
    rw [show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at ht
    exact ht

theorem local_column {A B : Square ℂ n} (ha : Controlled A (1 / 20) (1 / 20))
    (j : Fin n) (h : ∀ r c, c ≠ j → A r c = B r c) :
    ((n : ℝ) + 1) * ‖B.permanent / A.permanent - 1‖ ≤
      3 * (‖∑ i, (B i j - A i j)‖ + 1 / ((n : ℝ) + 1) * ∑ i, ‖B i j - A i j‖) :=
  local_column_of_residual ha (by norm_num) j h

def cost (E : Square ℂ n) (i j : Fin n) : ℝ :=
  ‖E i j‖ + 1 / (n : ℝ) * ∑ k, ‖E i k‖

theorem le_cost (E : Square ℂ n) (i j : Fin n) : ‖E i j‖ ≤ cost E i j :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _))

theorem cost_nonneg (E : Square ℂ n) (i j : Fin n) : 0 ≤ cost E i j :=
  (norm_nonneg _).trans (le_cost E i j)

private theorem row_omit {A E : Square ℂ (n + 1)} (ha : Controlled A (1 / 20) 0)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (i j : Fin (n + 1)) :
    ‖∑ k : Fin n, (A i (Equiv.swap 0 j k.succ) - 1)‖ ≤ ‖E i j‖ ∧
      (∑ k : Fin n, ‖A i (Equiv.swap 0 j k.succ) - 1‖) ≤ ∑ k, ‖E i k‖ := by
  constructor
  · rw [sum_delete (fun k ↦ A i k - 1), norm_le_zero_iff.mp (ha.rows i), zero_sub, norm_neg]
    exact he i j
  · have h := Equiv.sum_comp (Equiv.swap 0 j) (fun k ↦ ‖A i k - 1‖)
    rw [Fin.sum_univ_succ] at h
    apply le_trans _ (sum_le_sum (s := univ) (fun k _ ↦ he i k))
    rw [← h]
    exact le_add_of_nonneg_left (norm_nonneg _)

theorem local_ratio {A E : Square ℂ (n + 1)} (ha : Controlled A (1 / 20) 0)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (j i : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ) * ‖minorRatio A j i - 1‖ ≤ 3 * (cost E i j + cost E 0 j) := by
  obtain rfl | hi := eq_or_ne i 0
  · rw [minorRatio, div_self (permanent_ne_zero (ha.near.minor 0 j) le_rfl),
      sub_self, norm_zero, mul_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (cost_nonneg ..) (cost_nonneg ..))
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have hc := (ha.minor 0 j).transpose
  rw [zero_add] at hc
  have h := local_column (B := (minor A r.succ j)ᵀ) hc r
    (fun a b hb ↦ (minor_row_eq A r j hb a).symm)
  simp only [permanent_transpose, transpose_apply, minor, submatrix_apply,
    Equiv.swap_apply_right, Equiv.swap_self, Equiv.refl_apply] at h
  rw [Nat.cast_succ]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let f (i : Fin (n + 1)) (k : Fin n) := A i (Equiv.swap 0 j k.succ) - 1
  have hv := row_omit ha he 0 j
  have hw := row_omit ha he r.succ j
  have hs : ‖∑ k, (f 0 k - f r.succ k)‖ ≤ ‖E 0 j‖ + ‖E r.succ j‖ := by
    rw [sum_sub_distrib]
    exact norm_sub_le_of_le hv.1 hw.1
  have ht : (∑ k, ‖f 0 k - f r.succ k‖) ≤ (∑ k, ‖E 0 k‖) + ∑ k, ‖E r.succ k‖ := by
    apply le_trans _ (add_le_add hv.2 hw.2)
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ ↦ norm_sub_le _ _
  simp only [f, sub_sub_sub_cancel_right] at hs ht
  apply (add_le_add hs (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 1 / ((n : ℝ) + 1) by positivity))).trans
  unfold cost
  rw [Nat.cast_succ]
  exact le_of_eq (by ring)

end
end
end Sudoku
