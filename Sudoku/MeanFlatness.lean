module

public import Sudoku.Envelope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Zero-free permanents under bounds on absolute line means

The envelope is large by comparison to the all-ones matrix. A deep minor
cannot attain it by a column-sum bound. A shallow maximizing minor cannot
have a parent: its siblings differ by little, so expansion of the parent
gives a larger weighted value.
-/

namespace Sudoku
@[expose] public section
open Finset Matrix
noncomputable section
variable {n N : ℕ} {w : ℝ}

structure Budget (A : Square ℂ n) (w : ℝ) : Prop where
  rows : ∀ i, ∑ j, ‖A i j - 1‖ ≤ w / 32
  cols : ∀ j, ∑ i, ‖A i j - 1‖ ≤ w / 32

namespace Budget

theorem minor {A : Square ℂ (n + 1)} (ha : Budget A w) (i j : Fin (n + 1)) :
    Budget (Sudoku.minor A i j) w :=
  ⟨fun r ↦ (sum_skip_le (fun c ↦ A (Equiv.swap 0 i r.succ) c - 1) j).trans (ha.rows _),
    fun c ↦ (sum_skip_le (fun r ↦ A r (Equiv.swap 0 j c.succ) - 1) i).trans (ha.cols _)⟩

theorem lower {A : Square ℂ n} (ha : Budget A w) (hw : 0 < w) (hn : (n : ℝ) = 128 * w) :
    16 ^ n * w ^ n < envelope w A := by
  have hn0 : n ≠ 0 := by intro he; rw [he, Nat.cast_zero] at hn; linarith
  have he := Real.pow_div_factorial_le_exp n (Nat.cast_nonneg _) n
  have hpow := Real.exp_nat_mul 1 n
  rw [mul_one] at hpow
  rw [hpow, div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))] at he
  have ht := factorial_le_envelope hw (A := A) (fun j ↦ (ha.cols j).trans (by linarith))
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (3 : ℝ) ^ n * 2 ^ n)
  calc
    _ = (3 * 2 * (16 * w)) ^ n := by simp only [mul_pow]
    _ < (n : ℝ) ^ n := pow_lt_pow_left₀ (by linarith) (by positivity) hn0
    _ ≤ _ := he
    _ ≤ (3 : ℝ) ^ n * (2 ^ n * envelope w A) := mul_le_mul
      (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _) ht
        (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc]

theorem upper {A : Square ℂ n} (ha : Budget A w) (hw : 0 < w) (hn : (n : ℝ) ≤ 128 * w) :
    envelope w A ≤ (256 * w) ^ n := by
  induction n with
  | zero => simp [envelope, permanent_isEmpty]
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hu (i j) := ih (ha.minor i j) (by linarith)
    rw [pow_succ']
    rcases envelope_cases w A with he | ⟨i,j,he⟩
    · have hs : ∑ i, ‖A i 0‖ ≤ 256 * w := by
        have h := sum_le_sum (s := univ) (fun i _ ↦ norm_le_norm_sub_add (A i 0) 1)
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          norm_one, mul_one, Nat.cast_succ] at h
        linarith [ha.cols 0]
      rw [he, expand_column A 0]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (256 * w) ^ n))
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_le_envelope _ _).trans (hu i 0)) (norm_nonneg _)
    · rw [he]
      exact mul_le_mul (by linarith) (hu i j) (envelope_nonneg _ _) (by positivity)

private theorem shallow {A : Square ℂ n} (ha : Budget A w) (hw : 0 < w)
    (hN : (N : ℝ) = 128 * w) (hn : n ≤ N) (hl : 16 ^ N * w ^ n < envelope w A) :
    64 * w < (n : ℝ) := by
  have hu := ha.upper hw ((Nat.cast_le.mpr hn).trans_eq hN)
  have ht := hl.trans_le hu
  rw [mul_pow, show (256 : ℝ) = 16 ^ 2 by norm_num, ← pow_mul] at ht
  have hp := lt_of_mul_lt_mul_right ht (by positivity : 0 ≤ w ^ n)
  have h : N < 2 * n := lt_of_not_ge fun h ↦
    hp.not_ge (pow_le_pow_right₀ (by norm_num) h)
  have hh : (N : ℝ) < 2 * n := by exact_mod_cast h
  linarith

end Budget

private theorem sibling_zero {A : Square ℂ (n + 1)} (ha : Budget A w) (hw : 0 < w)
    (j i : Fin (n + 1)) {M : ℝ} (hm : 0 ≤ M) (hu : envelope w (minor A 0 j) ≤ M) :
    ‖(minor A i j).permanent - (minor A 0 j).permanent‖ ≤ M / 16 := by
  obtain rfl | hi := eq_or_ne i 0
  · rw [sub_self, norm_zero]; positivity
  obtain ⟨r,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  cases n
  · exact Fin.elim0 r
  have hd : ∑ c, ‖minor A r.succ j r c - minor A 0 j r c‖ ≤ w / 16 := by
    have h (c) : ‖minor A r.succ j r c - minor A 0 j r c‖ ≤
        ‖minor A r.succ j r c - 1‖ + ‖minor A 0 j r c - 1‖ := by
      rw [← sub_sub_sub_cancel_right (minor A r.succ j r c) (minor A 0 j r c) 1]
      exact norm_sub_le _ _
    apply (sum_le_sum (s := univ) fun c _ ↦ h c).trans
    rw [sum_add_distrib]
    linarith [(ha.minor r.succ j).rows r, (ha.minor 0 j).rows r]
  rw [← permanent_transpose, ← permanent_transpose (minor A 0 j)]
  apply le_trans (permanent_diff_le (A := (minor A 0 j)ᵀ) (B := (minor A r.succ j)ᵀ) (j := r)
    (fun a b hb ↦ (minor_row_eq A r j hb a).symm) hd
    (div_nonneg hm hw.le : 0 ≤ M / w) ?_)
  · rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hw.ne']
  intro i
  rw [show minor (minor A 0 j)ᵀ i r = (minor (minor A 0 j) r i)ᵀ by rfl,
    permanent_transpose, le_div_iff₀ hw, mul_comm]
  exact (mul_le_mul_of_nonneg_left (norm_le_envelope _ _) hw.le).trans
    ((envelope_minor w _ _ _).trans hu)

theorem parent_error {A : Square ℂ (n + 1)} (ha : Budget A w) (hw : 0 < w)
    (i j : Fin (n + 1)) {M : ℝ} (hm : 0 ≤ M) (hu : envelope w A ≤ w * M) :
    ‖A.permanent - ((n + 1 : ℕ) : ℂ) * (minor A i j).permanent‖ ≤
      (w / 32 + ((n + 1 : ℕ) : ℝ) / 8) * M := by
  have hb (r) : envelope w (minor A r j) ≤ M :=
    le_of_mul_le_mul_left ((envelope_minor w A r j).trans hu) hw
  have hs (r) := sibling_zero ha hw j r hm (hb 0)
  let p (r) := (minor A r j).permanent
  have he (r) : ‖A r j * p r - p i‖ ≤ ‖A r j - 1‖ * M + M / 8 := by
    rw [show A r j * p r - p i =
      (A r j - 1) * p r + ((p r - p 0) - (p i - p 0)) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ((norm_le_envelope _ _).trans (hb r))
      (norm_nonneg _)) ?_
    exact (norm_sub_le_of_le (hs r) (hs i)).trans (by linarith)
  have ht := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun r _ ↦ he r)
  rw [sum_sub_distrib, sum_const, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, ← sum_mul] at ht
  rw [expand_column A j]
  exact ht.trans (by linarith [mul_le_mul_of_nonneg_right (ha.cols j) hm])

private theorem attain_top {A : Square ℂ n} (ha : Budget A w) (hw : 0 < w)
    (hN : (N : ℝ) = 128 * w) (hn : n ≤ N) (hl : 16 ^ N * w ^ n < envelope w A) :
    envelope w A = ‖A.permanent‖ := by
  induction n with
  | zero => rw [envelope]
  | succ n ih =>
    have hk := ha.shallow hw hN hn hl
    rcases envelope_cases w A with h | ⟨i,j,h⟩
    · exact h
    have hs : 16 ^ N * w ^ n < envelope w (minor A i j) := by
      rw [h, pow_succ', mul_left_comm] at hl
      exact lt_of_mul_lt_mul_left hl hw.le
    have he := ih (ha.minor i j) (Nat.le_of_succ_le hn) hs
    have hp : 0 < envelope w (minor A i j) := lt_trans (by positivity) hs
    have ht := parent_error ha hw i j hp.le h.le
    rw [norm_sub_rev] at ht
    have hu := (norm_sub_norm_le _ _).trans ht
    rw [norm_mul, Complex.norm_natCast, ← he] at hu
    have hb := (norm_le_envelope w A).trans_eq h
    exfalso
    linarith [mul_lt_mul_of_pos_right hk hp, mul_pos hw hp]

theorem Budget.attain {A : Square ℂ n} (ha : Budget A w) (hw : 0 < w)
    (hn : (n : ℝ) = 128 * w) : envelope w A = ‖A.permanent‖ :=
  attain_top ha hw hn le_rfl (ha.lower hw hn)

/-- No pointwise bound on the entries is required. -/
theorem permanent_ne_zero_of_means {A : Square ℂ n}
    (hr : ∀ i, ∑ j, ‖A i j - 1‖ ≤ (n : ℝ) / 4096)
    (hc : ∀ j, ∑ i, ‖A i j - 1‖ ≤ (n : ℝ) / 4096) : A.permanent ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [permanent_isEmpty]; exact one_ne_zero
  have ha : Budget A ((n : ℝ) / 128) := by
    constructor
    · intro i; linarith [hr i]
    · intro j; linarith [hc j]
  have hw : 0 < (n : ℝ) / 128 := by positivity
  have he : (n : ℝ) = 128 * ((n : ℝ) / 128) := by ring
  have hl := ha.lower hw he
  rw [ha.attain hw he] at hl
  exact norm_pos_iff.mp (lt_trans (by positivity) hl)

theorem column_change_of_means {A B : Square ℂ n}
    (hr : ∀ i, ∑ j, ‖A i j - 1‖ ≤ (n : ℝ) / 4096)
    (hc : ∀ j, ∑ i, ‖A i j - 1‖ ≤ (n : ℝ) / 4096)
    (j : Fin n) (h : ∀ r c, c ≠ j → A r c = B r c) :
    (n : ℝ) * ‖B.permanent / A.permanent - 1‖ ≤ 128 * ∑ i, ‖B i j - A i j‖ := by
  cases n
  · exact Fin.elim0 j
  rename_i n
  let w := ((n + 1 : ℕ) : ℝ) / 128
  have hw : 0 < w := by unfold w; positivity
  have ha : Budget A w := by
    unfold w
    constructor
    · intro i; linarith [hr i]
    · intro i; linarith [hc i]
  have hp := permanent_ne_zero_of_means hr hc
  have hu (i) : ‖(minor A i j).permanent‖ ≤ ‖A.permanent‖ / w := by
    rw [le_div_iff₀ hw, mul_comm]
    exact (mul_le_mul_of_nonneg_left (norm_le_envelope _ _) hw.le).trans
      ((envelope_minor w A i j).trans_eq (ha.attain hw (by unfold w; ring)))
  have ht := permanent_diff_le h le_rfl (div_nonneg (norm_nonneg _) hw.le) hu
  rw [div_sub_one hp, norm_div, ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.mpr hp)]
  apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans_eq
  rw [show ((n + 1 : ℕ) : ℝ) = 128 * w by unfold w; ring,
    mul_assoc, mul_left_comm w, mul_div_cancel₀ _ hw.ne', mul_assoc]

end
end
end Sudoku
