module

public import Sudoku.DiscLetters

/-! # A centred column after deleting one row and column

The sum of the original column is small by exact cancellation against
the cofactors. Deletion preserves this if it misses the requested letter.
-/

namespace Sudoku.Network.PairMinor
@[expose] public section
open Finset
noncomputable section
variable {m n : ℕ} {w : ℝ}

theorem one_column {A B : Square ℂ n} (ha : Mild A w 3 3) (hw : 0 < w)
    (j : Fin n) (h : ∀ r c, c ≠ j → A r c = B r c) :
    w * ‖B.permanent‖ ≤
      (‖∑ i, B i j‖ + 18 / w * ∑ i, ‖B i j‖) * Sudoku.envelope w A := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let C : Square ℂ (n+1) := A.updateCol j (fun i ↦ B i j + A i j)
    have he (r c) (hc : c ≠ j) : A r c = C r c := (Matrix.updateCol_ne hc).symm
    have ht : C.permanent - A.permanent = B.permanent := by
      rw [expand_change he,expand_column A j,expand_change h,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp [C,add_mul]
    simpa only [ht,C,Matrix.updateCol_self,add_sub_cancel_right] using ha.local_change hw j he

theorem sum_bound {A B : Square ℂ (n+1)} (ha : Regular A 3)
    (j : Fin (n+1)) (h : ∀ r c, c ≠ j → A r c = B r c) (hb : B.permanent = 0) :
    ((n+1:ℕ):ℝ) * ‖∑ i, B i j‖ ≤ 589824 * ∑ i, ‖B i j‖ := by
  have he : (∑ i, B i j) * A.permanent =
      ∑ i, B i j * (A.permanent - ((n+1:ℕ):ℂ) * (minor A i j).permanent) := by
    simp only [mul_sub,mul_left_comm (B _ j) ((n+1:ℕ):ℂ),sum_sub_distrib,
      ← mul_sum,← sum_mul,← expand_change h,hb,mul_zero,sub_zero]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ha.nonzero)
  rw [mul_assoc,← norm_mul,he]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans
  rw [mul_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_mul,mul_left_comm,norm_sub_rev]
  apply (mul_le_mul_of_nonneg_left (mean_minor_error ha (by ring) i j)
    (norm_nonneg _)).trans_eq
  ring

theorem deleted {A B : Square ℂ (n+1)} (ha : Regular A 3)
    (i j : Fin (n+1)) (l : Fin n) (h : ∀ r c, c ≠ skip j l → A r c = B r c)
    (hb : B.permanent = 0) (hs : ∑ r, ‖B r (skip j l)‖ ≤ 4096)
    (hi : ((n+1:ℕ):ℝ) * ‖B i (skip j l)‖ ≤ 4096) :
    ((n+1:ℕ):ℝ)^3 * ‖(minor B i j).permanent‖ ≤ 10^14 * ‖A.permanent‖ := by
  let M := ((n+1:ℕ):ℝ)
  have hm : 0 < M := by unfold M; positivity
  have hw : 0 < M/128 := by positivity
  have hu : M * ‖∑ r, minor B i j r l‖ ≤ 3*10^9 := by
    have he : ∑ r, minor B i j r l = (∑ r, B r (skip j l)) - B i (skip j l) := by
      rw [sum_skip i (fun r ↦ B r (skip j l)),add_sub_cancel_left]
      rfl
    rw [he]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hm.le).trans
    unfold M
    linarith [sum_bound ha _ h hb]
  have hv : ∑ r, ‖minor B i j r l‖ ≤ 4096 :=
    (Plan.skip_sum_le i (fun r ↦ ‖B r (skip j l)‖) (fun _ ↦ norm_nonneg _)).trans hs
  have hd : Mild (minor A i j) (M/128) 3 3 := by
    simpa only [zero_add] using ha.minor i j
  have ht := one_column (B := minor B i j) hd hw l
    (fun r c hc ↦ h (skip i r) (skip j c) (fun he ↦ hc (skip_inj j he)))
  have hc : M * (‖∑ r, minor B i j r l‖ + 18 / (M/128) * ∑ r, ‖minor B i j r l‖) ≤
      4*10^9 := by
    rw [mul_add,← mul_assoc M (18 / _),show M * (18 / (M/128)) = 2304 by field_simp; norm_num]
    linarith
  have hx := mul_le_mul_of_nonneg_left ht hm.le
  rw [← mul_assoc M _ (Sudoku.envelope _ _)] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_right hc (envelope_nonneg _ _))
  have he := envelope_minor (M/128) A i j
  rw [ha.budget.attain hw (by ring)] at he
  change M^3 * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hy hw.le,he,norm_nonneg A.permanent]

end
end
end Sudoku.Network.PairMinor
