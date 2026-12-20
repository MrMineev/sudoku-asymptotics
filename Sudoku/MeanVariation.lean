module

public import Sudoku.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A Frobenius estimate under absolute line bounds

Only the line means need be small. Individual deviations can be as
large as three. Charge a minor exchange to the omitted entries and
the mean absolute deviations in the exchanged rows.
-/

namespace Sudoku
@[expose] public section
open Finset Matrix
noncomputable section
namespace Mean
variable {m n : ℕ} {w : ℝ}

def toll (E : Square ℂ m) (w : ℝ) (i j : Fin m) :=
  ‖E i j‖ + 18 / w * ∑ k, ‖E i k‖

private theorem omitted {A E : Square ℂ (n + 1)} (ha : Mild A w 3 0)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (i j : Fin (n + 1)) :
    ‖∑ k : Fin n, (A i (Equiv.swap 0 j k.succ) - 1)‖ ≤ ‖E i j‖ ∧
    (∑ k : Fin n, ‖A i (Equiv.swap 0 j k.succ) - 1‖) ≤ ∑ k, ‖E i k‖ := by
  constructor
  · rw [sum_delete (fun k ↦ A i k - 1), norm_le_zero_iff.mp (ha.residual.rows i),
      zero_sub, norm_neg]
    exact he i j
  · exact (sum_skip_le (fun k ↦ A i k - 1) j).trans (sum_le_sum fun k _ ↦ he i k)

theorem local_minor {A E : Square ℂ (n + 1)} (ha : Mild A w 3 0) (hw : 0 < w)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (i j : Fin (n + 1)) :
    w ^ 2 * ‖(minor A i j).permanent - (minor A 0 j).permanent‖ ≤
      (toll E w i j + toll E w 0 j) * envelope w A := by
  have hu := envelope_nonneg w A
  have ht (r) : 0 ≤ toll E w r j := by unfold toll; positivity
  obtain rfl | hi := eq_or_ne i 0
  · rw [sub_self, norm_zero, mul_zero]
    exact mul_nonneg (add_nonneg (ht _) (ht _)) hu
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have hc := (ha.minor 0 j).transpose
  rw [zero_add] at hc
  have h := hc.local_change (B := (minor A r.succ j)ᵀ) hw r
    (fun a b hb ↦ (minor_row_eq A r j hb a).symm)
  rw [permanent_transpose, permanent_transpose, envelope_transpose] at h
  rw [sq, mul_assoc]
  apply (mul_le_mul_of_nonneg_left h hw.le).trans
  rw [mul_left_comm]
  apply mul_le_mul _ (envelope_minor _ _ _ _) (mul_nonneg hw.le (envelope_nonneg ..))
    (add_nonneg (ht _) (ht _))
  simp only [transpose_apply, minor, submatrix_apply, Equiv.swap_apply_right,
    Equiv.swap_self, Equiv.refl_apply]
  let f (i : Fin (n + 1)) (k : Fin n) := A i (Equiv.swap 0 j k.succ) - 1
  have hx := omitted ha he 0 j
  have hy := omitted ha he r.succ j
  have hs : ‖∑ k, (f 0 k - f r.succ k)‖ ≤ ‖E 0 j‖ + ‖E r.succ j‖ := by
    rw [sum_sub_distrib]; exact norm_sub_le_of_le hx.1 hy.1
  have hd : (∑ k, ‖f 0 k - f r.succ k‖) ≤ (∑ k, ‖E 0 k‖) + ∑ k, ‖E r.succ k‖ := by
    apply le_trans _ (add_le_add hx.2 hy.2)
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ ↦ norm_sub_le _ _
  simp only [f, sub_sub_sub_cancel_right] at hs hd
  apply (add_le_add hs (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 18 / w))).trans
  exact le_of_eq (by unfold toll; ring)

private theorem pivot {A E : Square ℂ (n + 1)} (ha : Mild A w 3 0) (hw : 0 < w)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (j : Fin (n + 1)) (hs : ∑ i, E i j = 0)
    (hp : ∀ i, toll E w 0 j ≤ toll E w i j) :
    w ^ 2 * ‖(A.updateCol j (fun i ↦ E i j)).permanent‖ ≤
      (∑ i, ‖E i j‖ * (2 * toll E w i j)) * envelope w A := by
  let p (i) := (minor A i j).permanent
  have hu := envelope_nonneg w A
  have hv : (A.updateCol j (fun i ↦ E i j)).permanent =
      ∑ i, E i j * (p i - p 0) := by
    rw [expand_change (A := A) (j := j) (fun _ _ hk ↦ (updateCol_ne hk).symm)]
    simp only [updateCol_self, mul_sub, sum_sub_distrib, ← sum_mul, hs, zero_mul, sub_zero, p]
  rw [hv, sum_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [norm_mul, mul_left_comm, mul_assoc ‖E i j‖]
  exact mul_le_mul_of_nonneg_left ((local_minor ha hw he i j).trans
    (mul_le_mul_of_nonneg_right (by linarith [hp i]) hu)) (norm_nonneg _)

theorem column {A E : Square ℂ m} (ha : Mild A w 3 0) (hw : 0 < w)
    (hn : (m : ℝ) = 128 * w)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (j : Fin m) (hs : ∑ i, E i j = 0) :
    w ^ 2 * ‖(A.updateCol j (fun i ↦ E i j)).permanent‖ ≤
      (∑ i, ‖E i j‖ * (2 * toll E w i j)) * ‖A.permanent‖ := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ n =>
    obtain ⟨i, _, hi⟩ := exists_min_image univ (fun i ↦ toll E w i j) univ_nonempty
    let σ := Equiv.swap 0 i
    let B := A.submatrix σ id
    let F := E.submatrix σ id
    have hb : Mild B w 3 0 := by
      refine ⟨⟨fun r ↦ ha.budget.rows (σ r), fun c ↦ ?_⟩,
        ⟨fun r c ↦ ha.residual.near (σ r) c, fun r ↦ ha.residual.rows (σ r), fun c ↦ ?_⟩⟩
      · exact (Equiv.sum_comp σ (fun r ↦ ‖A r c - 1‖)).trans_le (ha.budget.cols c)
      · change ‖∑ r, (A (σ r) c - 1)‖ ≤ _
        rw [Equiv.sum_comp σ (fun r ↦ A r c - 1)]
        exact ha.residual.cols c
    have hp (r) : toll F w 0 j ≤ toll F w r j := by
      change toll E w (σ 0) j ≤ toll E w (σ r) j
      rw [show σ 0 = i from Equiv.swap_apply_left _ _]
      exact hi _ (mem_univ _)
    have hsum : ∑ r, F r j = 0 := (Equiv.sum_comp σ (fun r ↦ E r j)).trans hs
    have ht := pivot hb hw (E := F) (fun r c ↦ he (σ r) c) j hsum hp
    have hv : B.updateCol j (fun r ↦ F r j) =
        (A.updateCol j (fun r ↦ E r j)).submatrix σ id := by
      ext r c; simp [B, F, updateCol_apply]
    have hc : (∑ r, ‖F r j‖ * (2 * toll F w r j)) = ∑ r, ‖E r j‖ * (2 * toll E w r j) :=
      Equiv.sum_comp σ (fun r ↦ ‖E r j‖ * (2 * toll E w r j))
    rw [hv, permanent_permute_cols, hc, hb.budget.attain hw hn,
      show B.permanent = A.permanent from permanent_permute_cols _ _] at ht
    exact ht

def squares (E : Square ℂ m) := ∑ i, ∑ j, ‖E i j‖ ^ 2

private theorem total (E : Square ℂ m) (hw : 0 < w) (hn : (m : ℝ) = 128 * w) :
    (∑ j, ∑ i, ‖E i j‖ * (2 * toll E w i j)) ≤ 4610 * squares E := by
  rw [sum_comm, squares, mul_sum]
  apply sum_le_sum
  intro i _
  have h : (∑ j, ‖E i j‖) ^ 2 ≤ (m : ℝ) * ∑ j, ‖E i j‖ ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m ↦ (1 : ℝ)) (fun j ↦ ‖E i j‖)
  have he (j) : ‖E i j‖ * (2 * toll E w i j) =
      2 * ‖E i j‖ ^ 2 + ‖E i j‖ * (36 / w * ∑ k, ‖E i k‖) := by unfold toll; ring
  simp only [he, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [hn] at h
  field_simp
  linarith

theorem variation_bound {A E : Square ℂ m} (hm : 0 < m) (ha : Regular A 3)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (hs : ∀ j, ∑ i, E i j = 0) :
    (m : ℝ) ^ 2 * ‖response A E‖ ≤ 75530240 * squares E := by
  let w := (m : ℝ) / 128
  have hw : 0 < w := by unfold w; positivity
  have hn : (m : ℝ) = 128 * w := by unfold w; ring
  have h : w ^ 2 * ‖∑ j, (A.updateCol j (fun i ↦ E i j)).permanent‖ ≤
      4610 * squares E * ‖A.permanent‖ := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans
    rw [mul_sum]
    apply (sum_le_sum fun j _ ↦ column ha hw hn he j (hs j)).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (total E hw hn) (norm_nonneg _)
  rw [response, norm_div, ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.mpr ha.nonzero), hn]
  linarith only [h]

end Mean
end
end
end Sudoku
