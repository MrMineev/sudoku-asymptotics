module

public import Sudoku.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A column exchange to first order, with a quadratic error -/

namespace Sudoku
@[expose] public section
open Finset Matrix
noncomputable section
variable {n : ℕ}

theorem sum_sq_bound (q : Fin n → ℝ) :
    (∑ i, q i) ^ 2 ≤ (n : ℝ) * ∑ i, q i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n ↦ (1 : ℝ)) q

private theorem weighted_error {a b z : Fin n → ℂ} {q : Fin n → ℝ} (hn : 0 < n)
    (ha : ∀ i, ‖a i - 1‖ ≤ 1 / 20) (hz : ∀ i, ‖z i - 1‖ ≤ 3 * (1 / 20))
    (hd : ∀ i, ‖b i - a i‖ ≤ q i)
    (hk : ∀ i, (n : ℝ) * ‖z i - 1‖ ≤ 6 * q i) :
    (n : ℝ) * ‖(n : ℂ) * ((∑ i, b i * z i) / (∑ i, a i * z i) - 1) -
      ∑ i, (b i - a i)‖ ≤
      25 * ((∑ i, q i ^ 2) + ‖∑ i, (a i - 1)‖ ^ 2 + ‖∑ i, (b i - a i)‖ ^ 2) := by
  let s := ∑ i, a i * z i
  let u := ∑ i, b i * z i
  let d := ∑ i, (b i - a i)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 79 / 100 * n ≤ ‖s‖ := weighted_lower le_rfl ha hz
  have hp : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) hl
  let c := ∑ i, (a i - 1)
  have hs : (n : ℝ) * ‖s - n - c‖ ≤ 12 * ∑ i, q i := by
    have hh : s - n - c = ∑ i, a i * (z i - 1) := by
      simp [s, c, mul_sub, sum_sub_distrib, nsmul_eq_mul]
    rw [hh]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i _
    have h₁ := norm_le_norm_sub_add (a i) 1
    rw [norm_one] at h₁
    have h₂ : ‖a i‖ ≤ 2 := by linarith [ha i]
    rw [norm_mul, mul_left_comm]
    linarith [hk i, mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (n : ℝ) * ‖z i - 1‖ by positivity)]
  have hd' : ‖d‖ ≤ ∑ i, q i := (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ hd i)
  have he : (n : ℝ) * ‖u - s - d‖ ≤ 6 * ∑ i, q i ^ 2 := by
    have hh : u - s - d = ∑ i, (b i - a i) * (z i - 1) := by
      simp only [u, s, d, mul_sub, sub_mul, mul_one, sum_sub_distrib]
    rw [hh]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i _
    rw [norm_mul, mul_left_comm]
    apply (mul_le_mul (hd i) (hk i) (by positivity) ((norm_nonneg _).trans (hd i))).trans
    exact le_of_eq (by ring)
  let Q := (∑ i, q i ^ 2) + ‖c‖ ^ 2 + ‖d‖ ^ 2
  have hsn : 0 ≤ ∑ i, q i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : ‖(n : ℂ) * (u - s - d) - (s - n) * d‖ ≤ 19 * Q := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have ht := mul_le_mul hs hd' (norm_nonneg _) ((by positivity : 0 ≤ (n : ℝ) *
      ‖s - n - c‖).trans hs)
    have ht' : ‖s - n - c‖ * ‖d‖ ≤ 12 * ∑ i, q i ^ 2 := by
      apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n by positivity)).mp
      linarith [sum_sq_bound q]
    unfold Q
    linarith [mul_le_mul_of_nonneg_right (norm_le_norm_sub_add (s - n) c) (norm_nonneg d),
      sq_nonneg (‖c‖ - ‖d‖), sq_nonneg ‖c‖, sq_nonneg ‖d‖]
  change (n : ℝ) * ‖(n : ℂ) * (u / s - 1) - d‖ ≤ _
  rw [show (n : ℂ) * (u / s - 1) - d =
    ((n : ℂ) * (u - s - d) - (s - n) * d) / s by
      rw [eq_div_iff (norm_pos_iff.mp hp), sub_mul, mul_assoc, sub_mul,
        div_mul_cancel₀ _ (norm_pos_iff.mp hp)]; ring,
    norm_div, ← mul_div_assoc, div_le_iff₀ hp]
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
  change (n : ℝ) * (19 * Q) ≤ 25 * Q * ‖s‖
  have hQ : 0 ≤ Q := by unfold Q; positivity
  nlinarith [mul_le_mul_of_nonneg_right hl hQ, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hQ]

def residualCost (A : Square ℂ n) (i j : Fin n) : ℝ :=
  ‖∑ k, (A i k - 1)‖ + ‖A i j - 1‖ + 2 / (n : ℝ) * ∑ k, ‖A i k - 1‖

private theorem pivot_error {A : Square ℂ (n + 1)} (ha : Controlled A (1 / 20) (1 / 20))
    (j i : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ) * ‖minorRatio A j i - 1‖ ≤
      3 * (residualCost A 0 j + residualCost A i j) := by
  obtain rfl | hi := eq_or_ne i 0
  · rw [minorRatio, div_self (permanent_ne_zero (ha.near.minor 0 j) le_rfl),
      sub_self, norm_zero, mul_zero]
    have hs : 0 ≤ ∑ k, ‖A 0 k - 1‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    unfold residualCost
    positivity
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have h := local_column_of_residual (B := (minor A r.succ j)ᵀ) (κ := 2)
    (ha.minor 0 j).transpose (by norm_num) r (fun a b hb ↦ (minor_row_eq A r j hb a).symm)
  simp only [permanent_transpose, transpose_apply, minor, submatrix_apply,
    Equiv.swap_apply_right, Equiv.swap_self, Equiv.refl_apply] at h
  let f (i : Fin (n + 1)) (k : Fin n) := A i (Equiv.swap 0 j k.succ) - 1
  have hs (i) : ‖∑ k, f i k‖ ≤ ‖∑ k, (A i k - 1)‖ + ‖A i j - 1‖ := by
    unfold f
    rw [sum_delete (fun k ↦ A i k - 1)]
    exact norm_sub_le _ _
  have ht (i) : (∑ k, ‖f i k‖) ≤ ∑ k, ‖A i k - 1‖ := by
    rw [← Equiv.sum_comp (Equiv.swap 0 j) (fun k ↦ ‖A i k - 1‖), Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hu := norm_sub_le_of_le (hs 0) (hs r.succ)
  rw [← sum_sub_distrib] at hu
  have hv := add_le_add (ht 0) (ht r.succ)
  rw [← sum_add_distrib] at hv
  have hw := (sum_le_sum (s := univ) (fun k _ ↦ norm_sub_le (f 0 k) (f r.succ k))).trans hv
  simp only [f, sub_sub_sub_cancel_right] at hu hw
  rw [Nat.cast_succ]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (add_le_add hu (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 2 / ((n : ℝ) + 1) by positivity))).trans
  unfold residualCost
  rw [Nat.cast_succ]
  exact le_of_eq (by ring)

theorem exchange_error {A B : Square ℂ n} (ha : Controlled A (1 / 20) (1 / 20))
    (j : Fin n) (h : ∀ r c, c ≠ j → A r c = B r c)
    (hd : ∀ i, ‖B i j - A i j‖ ≤ residualCost A i j) :
    (n : ℝ) * ‖(n : ℂ) * (B.permanent / A.permanent - 1) - ∑ i, (B i j - A i j)‖ ≤
      25 * ((∑ i, residualCost A i j ^ 2) + ‖∑ i, (A i j - 1)‖ ^ 2 +
        ‖∑ i, (B i j - A i j)‖ ^ 2) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    obtain ⟨p, _, hp⟩ := exists_min_image univ (fun i ↦ residualCost A i j) univ_nonempty
    let σ := Equiv.swap 0 p
    let M := A.submatrix σ id
    let N := B.submatrix σ id
    have hm : Controlled M (1 / 20) (1 / 20) := by
      refine ⟨fun r c ↦ ha.near (σ r) c, fun r ↦ ha.rows (σ r), fun c ↦ ?_⟩
      change ‖∑ r, (A (σ r) c - 1)‖ ≤ _
      rw [Equiv.sum_comp σ (fun r ↦ A r c - 1)]
      exact ha.cols c
    have hk (i) : ((n + 1 : ℕ) : ℝ) * ‖minorRatio M j i - 1‖ ≤
        6 * residualCost A (σ i) j := by
      apply (pivot_error hm j i).trans
      change 3 * (residualCost A (σ 0) j + residualCost A (σ i) j) ≤ _
      rw [show σ 0 = p from Equiv.swap_apply_left _ _]
      linarith [hp (σ i) (mem_univ _)]
    have hh : ∀ r c, c ≠ j → M r c = N r c := fun r c ↦ h (σ r) c
    have ht := weighted_error (b := fun i ↦ N i j) (Nat.succ_pos n)
      (fun i ↦ hm.near i j) (minor_flatness hm.near le_rfl j) (fun i ↦ hd (σ i)) hk
    rw [normalized_expansion (A := M) (B := M) (j := j) (fun _ _ _ ↦ rfl),
      normalized_expansion hh, div_div_div_cancel_right₀
        (permanent_ne_zero (hm.near.minor 0 j) le_rfl)] at ht
    simp only [M, N, permanent_permute_cols, submatrix_apply, id_eq,
      Equiv.sum_comp σ (fun i ↦ B i j - A i j), Equiv.sum_comp σ (fun i ↦ A i j - 1),
      Equiv.sum_comp σ (fun i ↦ residualCost A i j ^ 2)] at ht
    exact ht

end
end
end Sudoku
