module

public import Sudoku.Residual
import Mathlib.Tactic.Linarith

/-! # Exchange of a line in large submatrices of a centred perturbation -/

namespace Sudoku
@[expose] public section
open Matrix Finset
variable {m n : ℕ} {δ : ℝ}

private theorem norm_restriction {f : Fin m → ℂ} (hf : ∀ i, ‖f i‖ ≤ δ)
    (hs : ‖∑ i, f i‖ ≤ 0) (r : Fin n ↪ Fin m) :
    ‖∑ i, f (r i)‖ ≤ ((m - n : ℕ) : ℝ) * δ := by
  have h := sum_add_sum_compl (univ.map r) f
  rw [sum_map, norm_le_zero_iff.mp hs] at h
  rw [← neg_eq_of_add_eq_zero_left h, norm_neg]
  apply (norm_sum_le _ _).trans
  simpa [card_compl, nsmul_eq_mul] using
    sum_le_card_nsmul (univ.map r)ᶜ (fun i ↦ ‖f i‖) δ (fun i _ ↦ hf i)

theorem Controlled.restrict {A : Square ℂ m} (ha : Controlled A δ 0)
    (r c : Fin n ↪ Fin m) :
    Controlled (A.submatrix r c) δ (((m - n : ℕ) : ℝ) * δ) :=
  ⟨fun i j ↦ ha.near (r i) (c j),
    fun i ↦ norm_restriction (ha.near (r i)) (ha.rows (r i)) c,
    fun j ↦ norm_restriction (fun i ↦ ha.near i (c j)) (ha.cols (c j)) r⟩

private theorem deletion_bound (hd : 0 ≤ δ) (hn : n < m) :
    δ ≤ ((m - n : ℕ) : ℝ) * δ := by
  have h : (1 : ℝ) ≤ ((m - n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  exact le_mul_of_one_le_left hd h

/-- Replacing one column after deleting `m - n` rows and columns.
The order of the retained indices may be chosen freely. -/
theorem exchange_column {A : Square ℂ m} (ha : Controlled A δ 0)
    (hd : δ ≤ 1 / 20) (hn : n < m) (r c c' : Fin n ↪ Fin m)
    (j : Fin n) (h : ∀ k, k ≠ j → c k = c' k) :
    (n : ℝ) * ‖(A.submatrix r c').permanent / (A.submatrix r c).permanent - 1‖ ≤
      5 * (((m - n : ℕ) : ℝ) * δ) := by
  have hd0 := (norm_nonneg _).trans (ha.near (r j) (c j))
  apply controlled_column (ha.restrict r c) (ha.restrict r c') hd (deletion_bound hd0 hn) j
  intro i k hk
  exact congrArg (A (r i)) (h k hk)

theorem exchange_row {A : Square ℂ m} (ha : Controlled A δ 0)
    (hd : δ ≤ 1 / 20) (hn : n < m) (r r' c : Fin n ↪ Fin m)
    (i : Fin n) (h : ∀ k, k ≠ i → r k = r' k) :
    (n : ℝ) * ‖(A.submatrix r' c).permanent / (A.submatrix r c).permanent - 1‖ ≤
      5 * (((m - n : ℕ) : ℝ) * δ) := by
  have hd0 := (norm_nonneg _).trans (ha.near (r i) (c i))
  apply controlled_row (ha.restrict r c) (ha.restrict r' c) hd (deletion_bound hd0 hn) i
  intro k j hk
  exact congrArg (fun a ↦ A a (c j)) (h k hk)

theorem centred_minor_ratio {A : Square ℂ (n + 1)} (ha : Controlled A δ 0)
    (hd : δ ≤ 1 / 20) (j i : Fin (n + 1)) :
    (n : ℝ) * ‖minorRatio A j i - 1‖ ≤ 5 * δ := by
  obtain rfl | h := eq_or_ne i 0
  · rw [minorRatio, div_self (permanent_ne_zero (ha.near.minor 0 j) hd),
      sub_self, norm_zero, mul_zero]
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (ha.near 0 j))
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
  simpa only [zero_add, minorRatio] using
    controlled_row (ha.minor 0 j) (ha.minor r.succ j) hd (by simp) r
      (fun a b hne ↦ (minor_row_eq A r j hne b).symm)

private theorem normalized_minor_bound {a z : Fin m → ℂ}
    (hm : 0 < m) (hd : δ ≤ 1 / 20) (ha : ∀ i, ‖a i - 1‖ ≤ δ)
    (hs : ‖∑ i, (a i - 1)‖ ≤ 0) (hz : ∀ i, ‖z i - 1‖ ≤ 3 * δ)
    (hk : ∀ i, (m : ℝ) * ‖z i - 1‖ ≤ 8 * δ) (i : Fin m) :
    (m : ℝ) * ‖(m : ℂ) * z i / (∑ r, a r * z r) - 1‖ ≤ 22 * δ := by
  let s := ∑ r, a r * z r
  have hl : 79 / 100 * m ≤ ‖s‖ := weighted_lower hd ha hz
  have hp : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) hl
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd0 := (norm_nonneg _).trans (ha i)
  have he (r : Fin m) : ‖a r * (z r - 1)‖ ≤ 9 * δ / m := by
    have h := norm_le_norm_sub_add (a r) 1
    rw [norm_one] at h
    have hu : ‖a r‖ ≤ 21 / 20 := by linarith [ha r]
    rw [norm_mul, le_div_iff₀ hm', mul_assoc, mul_comm _ (m : ℝ)]
    linarith [mul_le_mul hu (hk r) (mul_nonneg hm'.le (norm_nonneg _)) (by norm_num)]
  have hc := norm_le_zero_iff.mp hs
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sub_eq_zero] at hc
  have ht : ‖s - m‖ ≤ 9 * δ := by
    have h := norm_sum_fin_le he
    simp only [mul_sub, mul_one, sum_sub_distrib, hc, mul_div_cancel₀ _ hm'.ne'] at h
    exact h
  have hu : ‖(m : ℂ) * z i - s‖ ≤ 17 * δ := by
    have h := norm_sub_le_of_le (show ‖(m : ℂ) * z i - m‖ ≤ 8 * δ by
      rw [← mul_sub_one, norm_mul, Complex.norm_natCast]
      exact hk i) ht
    rw [sub_sub_sub_cancel_right] at h
    linarith
  change (m : ℝ) * ‖(m : ℂ) * z i / s - 1‖ ≤ _
  rw [div_sub_one (norm_pos_iff.mp hp), norm_div, ← mul_div_assoc, div_le_iff₀ hp]
  apply (mul_le_mul_of_nonneg_left hu hm'.le).trans
  nlinarith [mul_le_mul_of_nonneg_left hl hd0, mul_nonneg hm'.le hd0]

/-- Uniform first-minor estimate. The bound also covers dimension one. -/
theorem normalized_minor {A : Square ℂ (n + 1)} (ha : Controlled A δ 0)
    (hd : δ ≤ 1 / 20) (i j : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ) * ‖((n + 1 : ℕ) : ℂ) * (minor A i j).permanent /
      A.permanent - 1‖ ≤ 22 * δ := by
  have hz := minor_flatness ha.near hd j
  have hk (r : Fin (n + 1)) : ((n + 1 : ℕ) : ℝ) * ‖minorRatio A j r - 1‖ ≤ 8 * δ := by
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith [centred_minor_ratio ha hd j r, hz r]
  have h := normalized_minor_bound (Nat.succ_pos n) hd (fun r ↦ ha.near r j) (ha.cols j) hz hk i
  rw [normalized_expansion (A := A) (B := A) (j := j) (fun _ _ _ ↦ rfl),
    minorRatio, ← mul_div_assoc, div_div_div_cancel_right₀
      (permanent_ne_zero (ha.near.minor 0 j) hd)] at h
  exact h

end
end Sudoku
