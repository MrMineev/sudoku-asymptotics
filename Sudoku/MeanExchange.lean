module

public import Sudoku.MeanFlatness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation in exchanges of minors with sparse exceptional entries

Keep the original weight through all deletions. The envelope then bounds
the exchange error even for deep minors whose permanent may vanish.
-/

namespace Sudoku
@[expose] public section
open Finset Matrix
variable {n : ℕ} {w D L : ℝ}

theorem envelope_transpose (w : ℝ) (A : Square ℂ n) :
    envelope w Aᵀ = envelope w A := by
  induction n with
  | zero => rw [envelope, envelope, permanent_transpose]
  | succ n ih =>
    have h (A : Square ℂ (n + 1)) : envelope w Aᵀ ≤ envelope w A := by
      rcases envelope_cases w Aᵀ with he | ⟨i, j, he⟩
      · rw [he, permanent_transpose]; exact norm_le_envelope _ _
      rw [he, show minor Aᵀ i j = (minor A j i)ᵀ by rfl, ih]
      exact envelope_minor _ _ _ _
    exact le_antisymm (h A) (by simpa using h Aᵀ)

structure Mild (A : Square ℂ n) (w L D : ℝ) : Prop where
  budget : Budget A w
  residual : Controlled A L D

theorem Mild.transpose {A : Square ℂ n} (ha : Mild A w L D) : Mild Aᵀ w L D :=
  ⟨⟨ha.budget.cols, ha.budget.rows⟩, ha.residual.transpose⟩

theorem Mild.minor {A : Square ℂ (n + 1)} (ha : Mild A w L D) (i j : Fin (n + 1)) :
    Mild (Sudoku.minor A i j) w L (D + L) :=
  ⟨ha.budget.minor i j, ha.residual.minor i j⟩

private def Exchange (n : ℕ) (w L : ℝ) : Prop :=
  ∀ {D : ℝ} {A B : Square ℂ n}, L ≤ D → Mild A w L D → Mild B w L D →
    ∀ j, (∀ r c, c ≠ j → A r c = B r c) →
      w * ‖B.permanent - A.permanent‖ ≤ 3 * D * envelope w A

private theorem sibling {A : Square ℂ (n + 1)} (ha : Mild A w L D)
    (hw : 0 < w) (hd : 0 ≤ D) (ih : Exchange n w L) (j i : Fin (n + 1)) :
    w ^ 2 * ‖(minor A i j).permanent - (minor A 0 j).permanent‖ ≤
      3 * (D + L) * envelope w A := by
  have hl := (norm_nonneg _).trans (ha.residual.near i j)
  have hu := envelope_nonneg w A
  obtain rfl | h := eq_or_ne i 0
  · rw [sub_self, norm_zero, mul_zero]; positivity
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
  have ht := ih (by linarith : L ≤ D + L) (ha.minor 0 j).transpose
    (ha.minor r.succ j).transpose r (fun a b hb ↦ (minor_row_eq A r j hb a).symm)
  rw [permanent_transpose, permanent_transpose, envelope_transpose] at ht
  rw [sq, mul_assoc]
  apply (mul_le_mul_of_nonneg_left ht hw.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (envelope_minor _ _ _ _) (by positivity)

private theorem weighted_sum {f g : Fin n → ℂ} {a M : ℝ}
    (ha : 0 ≤ a) (hg : ∀ i, a * ‖g i‖ ≤ M) :
    a * ‖∑ i, f i * g i‖ ≤ (∑ i, ‖f i‖) * M := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha).trans
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hg i) (norm_nonneg _)

private theorem exchange (hw : 0 < w) (n : ℕ) : Exchange n w L := by
  induction n with
  | zero => exact fun _ _ _ j ↦ Fin.elim0 j
  | succ n ih =>
    intro D A B hD ha hb j h
    have hL := (norm_nonneg _).trans (ha.residual.near j j)
    have hd := hL.trans hD
    have hu := envelope_nonneg w A
    let f (i) := B i j - A i j
    let p (i) := (minor A i j).permanent
    have hf : ∑ i, ‖f i‖ ≤ w / 16 := by
      have he (i) : ‖f i‖ ≤ ‖B i j - 1‖ + ‖A i j - 1‖ := by
        unfold f
        rw [← sub_sub_sub_cancel_right (B i j) (A i j) 1]
        exact norm_sub_le _ _
      apply (sum_le_sum (s := univ) fun i _ ↦ he i).trans
      rw [sum_add_distrib]
      linarith [ha.budget.cols j, hb.budget.cols j]
    have hs : ‖∑ i, f i‖ ≤ 2 * D := by
      unfold f
      simp_rw [← sub_sub_sub_cancel_right (B _ j) (A _ j) 1]
      rw [sum_sub_distrib, two_mul]
      exact norm_sub_le_of_le (hb.residual.cols j) (ha.residual.cols j)
    have hp : w * ‖p 0‖ ≤ envelope w A :=
      (mul_le_mul_of_nonneg_left (norm_le_envelope _ _) hw.le).trans (envelope_minor _ _ _ _)
    have he : B.permanent - A.permanent =
        (∑ i, f i) * p 0 + ∑ i, f i * (p i - p 0) := by
      rw [expand_change h, expand_column A j]
      simp only [p, f, mul_sub, sub_mul, sum_sub_distrib, sum_mul]
      ring
    have ht := weighted_sum (f := f) (g := fun i ↦ p i - p 0) (sq_nonneg w)
      (sibling ha hw hd ih j)
    have hv := ht.trans (mul_le_mul_of_nonneg_right hf (by positivity))
    have hx := mul_le_mul hs hp (by positivity) (by positivity)
    rw [he]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw.le).trans
    rw [norm_mul]
    apply le_of_mul_le_mul_left _ hw
    linarith only [hv, mul_le_mul_of_nonneg_left hx hw.le,
      mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ w * envelope w A),
      show 0 ≤ w * D * envelope w A by positivity]

theorem Mild.sibling_bound {A : Square ℂ (n + 1)} (ha : Mild A w L 0)
    (hw : 0 < w) (j i : Fin (n + 1)) :
    w ^ 2 * ‖(Sudoku.minor A i j).permanent - (Sudoku.minor A 0 j).permanent‖ ≤
      3 * L * envelope w A := by
  simpa using sibling ha hw le_rfl (exchange hw n) j i

theorem Mild.residual_change {A B : Square ℂ n} (ha : Mild A w L D)
    (hw : 0 < w) (j : Fin n) (h : ∀ r c, c ≠ j → A r c = B r c) :
    w * ‖B.permanent - A.permanent‖ ≤
      (‖∑ i, (B i j - A i j)‖ + 3 * (D + L) / w * ∑ i, ‖B i j - A i j‖) * envelope w A := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let f (i) := B i j - A i j
    let p (i) := (Sudoku.minor A i j).permanent
    have hp : w * ‖p 0‖ ≤ envelope w A :=
      (mul_le_mul_of_nonneg_left (norm_le_envelope _ _) hw.le).trans (envelope_minor _ _ _ _)
    have he : B.permanent - A.permanent =
        (∑ i, f i) * p 0 + ∑ i, f i * (p i - p 0) := by
      rw [expand_change h, expand_column A j]
      simp only [p, f, mul_sub, sub_mul, sum_sub_distrib, sum_mul]
      ring
    have hs (i) : w * ‖p i - p 0‖ ≤ 3 * (D + L) / w * envelope w A := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hw]
      rw [mul_comm _ w,← mul_assoc,← sq]
      exact sibling ha hw ((norm_nonneg _).trans (ha.residual.cols j)) (exchange hw n) j i
    have ht := weighted_sum (f := f) (g := fun i ↦ p i - p 0) hw.le hs
    rw [he]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw.le).trans
    rw [norm_mul, mul_add, mul_left_comm]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) ht).trans_eq
      (by unfold f; ring)

theorem Mild.local_change {A B : Square ℂ n} (ha : Mild A w 3 3)
    (hw : 0 < w) (j : Fin n) (h : ∀ r c, c ≠ j → A r c = B r c) :
    w * ‖B.permanent - A.permanent‖ ≤
      (‖∑ i, (B i j - A i j)‖ + 18 / w * ∑ i, ‖B i j - A i j‖) * envelope w A := by
  simpa only [show (3:ℝ) * (3+3) = 18 by norm_num] using ha.residual_change hw j h

theorem residual_minor_error {A : Square ℂ (n + 1)} (ha : Mild A w L D)
    (hn : ((n + 1 : ℕ) : ℝ) = 128 * w) (i j : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ) *
      ‖((n + 1 : ℕ) : ℂ) * (minor A i j).permanent - A.permanent‖ ≤
      (196608 * L + 196736 * D) * ‖A.permanent‖ := by
  have hp : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hw : 0 < w := by linarith
  have hL := (norm_nonneg _).trans (ha.residual.near i j)
  let p (r) := (minor A r j).permanent
  have hd := (norm_nonneg _).trans (ha.residual.cols j)
  have hs (r) : w ^ 2 * ‖p i - p r‖ ≤ 6 * (D + L) * ‖A.permanent‖ := by
    rw [← sub_sub_sub_cancel_right (p i) (p r) (p 0)]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans
    rw [mul_add, ← ha.budget.attain hw hn]
    unfold p
    linarith only [sibling ha hw hd (exchange hw n) j i, sibling ha hw hd (exchange hw n) j r]
  have hc := ha.residual.cols j
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,mul_one,
    norm_sub_rev] at hc
  have he : ((n + 1 : ℕ) : ℂ) * p i - A.permanent =
      (((n + 1 : ℕ) : ℂ) - ∑ r, A r j) * p i +
      ∑ r, A r j * (p i - p r) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [expand_column A j, sub_mul]
    unfold p
    ring
  have hb : ∑ r, ‖A r j‖ ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
    have ht := sum_le_sum (s := univ) fun r _ ↦ norm_le_norm_sub_add (A r j) 1
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      norm_one, mul_one] at ht
    linarith [ha.budget.cols j]
  have ht := weighted_sum (f := fun r ↦ A r j) (g := fun r ↦ p i - p r) (sq_nonneg _) hs
  have hu := ht.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have hv : w * ‖p i‖ ≤ ‖A.permanent‖ := by
    rw [← ha.budget.attain hw hn]
    exact (mul_le_mul_of_nonneg_left (norm_le_envelope _ _) hw.le).trans (envelope_minor _ _ _ _)
  apply le_of_mul_le_mul_left _ hp
  change _ * (_ * ‖_ * p i - _‖) ≤ _
  rw [he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp.le) hp.le).trans
  rw [norm_mul]
  have hx := mul_le_mul hc hv (by positivity) hd
  rw [hn] at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_left hx hw.le]

theorem mean_minor_error {A : Square ℂ (n + 1)} (ha : Mild A w L 0)
    (hn : ((n + 1 : ℕ) : ℝ) = 128 * w) (i j : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ) *
      ‖((n + 1 : ℕ) : ℂ) * (minor A i j).permanent - A.permanent‖ ≤
      196608 * L * ‖A.permanent‖ := by
  simpa using residual_minor_error ha hn i j

end
end Sudoku
