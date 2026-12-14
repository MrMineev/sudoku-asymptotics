module

public import Sudoku.Residual
import Mathlib.Tactic.Linarith

/-! # Weighted maximum over all minors

Weight a minor by `w` per deleted line pair. Changing a column by at most
`w` in ℓ¹ can at most double this maximum, without any zero-free assumption.
-/

namespace Sudoku
@[expose] public section
open Finset Matrix
noncomputable section
variable {n : ℕ} {w : ℝ}

def envelope (w : ℝ) : {n : ℕ} → Square ℂ n → ℝ
  | 0, A => ‖A.permanent‖
  | n + 1, A => max ‖A.permanent‖
      (univ.sup' univ_nonempty fun e : Fin (n + 1) × Fin (n + 1) ↦
        w * envelope w (minor A e.1 e.2))

theorem norm_le_envelope (w : ℝ) (A : Square ℂ n) : ‖A.permanent‖ ≤ envelope w A := by
  cases n <;> rw [envelope]
  · exact le_max_left _ _

theorem envelope_nonneg (w : ℝ) (A : Square ℂ n) : 0 ≤ envelope w A :=
  (norm_nonneg _).trans (norm_le_envelope w A)

theorem envelope_minor (w : ℝ) (A : Square ℂ (n + 1)) (i j : Fin (n + 1)) :
    w * envelope w (minor A i j) ≤ envelope w A := by
  conv_rhs => rw [envelope]
  apply le_trans _ (le_max_right _ _)
  exact le_sup' (fun e ↦ w * envelope w (minor A e.1 e.2)) (mem_univ (i,j))

theorem envelope_cases (w : ℝ) (A : Square ℂ (n + 1)) :
    envelope w A = ‖A.permanent‖ ∨
      ∃ i j, envelope w A = w * envelope w (minor A i j) := by
  obtain ⟨⟨i,j⟩, _, he⟩ := exists_mem_eq_sup' univ_nonempty
    (fun e : Fin (n + 1) × Fin (n + 1) ↦ w * envelope w (minor A e.1 e.2))
  rw [envelope, he]
  exact (max_choice _ _).imp_right fun h ↦ ⟨i,j,h⟩

theorem permanent_diff_le {A B : Square ℂ (n + 1)} {j : Fin (n + 1)}
    (h : ∀ r c, c ≠ j → A r c = B r c)
    {D M : ℝ} (hd : ∑ i, ‖B i j - A i j‖ ≤ D) (hm : 0 ≤ M)
    (hu : ∀ i, ‖(minor A i j).permanent‖ ≤ M) :
    ‖B.permanent - A.permanent‖ ≤ D * M := by
  rw [expand_change h, expand_column A j, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hd hm)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

theorem sum_skip_le (f : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ∑ r : Fin n, ‖f (Equiv.swap 0 i r.succ)‖ ≤ ∑ r, ‖f r‖ := by
  rw [← Equiv.sum_comp (Equiv.swap 0 i) (fun r ↦ ‖f r‖),
    Fin.sum_univ_succ (fun r ↦ ‖f (Equiv.swap 0 i r)‖)]
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem envelope_change (hw : 0 < w) {A B : Square ℂ n} (j : Fin n)
    (h : ∀ r c, c ≠ j → A r c = B r c) (hd : ∑ i, ‖B i j - A i j‖ ≤ w) :
    envelope w B ≤ 2 * envelope w A := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rcases envelope_cases w B with he | ⟨a,b,he⟩
    · have hm : 0 ≤ envelope w A / w := div_nonneg (envelope_nonneg w A) hw.le
      have hu (i) : ‖(minor A i j).permanent‖ ≤ envelope w A / w := by
        apply (norm_le_envelope _ _).trans
        rw [le_div_iff₀ hw, mul_comm]
        exact envelope_minor w A i j
      have ht := permanent_diff_le h hd hm hu
      rw [mul_div_cancel₀ _ hw.ne'] at ht
      rw [he]
      linarith [norm_le_norm_sub_add B.permanent A.permanent, norm_le_envelope w A]
    · rw [he]
      have ht : envelope w (minor B a b) ≤ 2 * envelope w (minor A a b) := by
        by_cases hb : b = j
        · subst b
          rw [minor_eq_of_column h]
          linarith [envelope_nonneg w (minor B a j)]
        let σ := Equiv.swap 0 b
        have hne : σ.symm j ≠ 0 := by
          intro heq
          have ht := σ.apply_symm_apply j
          rw [heq, show σ 0 = b from Equiv.swap_apply_left 0 b] at ht
          exact hb ht
        obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hne
        have hkj : σ k.succ = j := by rw [hk, σ.apply_symm_apply]
        apply ih k
        · intro r c hc
          apply h
          exact fun heq ↦ hc (Fin.succ_injective _ (σ.injective (heq.trans hkj.symm)))
        · change ∑ r : Fin n, ‖B (Equiv.swap 0 a r.succ) (σ k.succ) -
            A (Equiv.swap 0 a r.succ) (σ k.succ)‖ ≤ _
          rw [hkj]
          exact (sum_skip_le (fun i ↦ B i j - A i j) a).trans hd
      apply (mul_le_mul_of_nonneg_left ht hw.le).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (envelope_minor w A a b) (by norm_num)

theorem factorial_le_envelope (hw : 0 < w) {A : Square ℂ n}
    (hc : ∀ j, ∑ i, ‖A i j - 1‖ ≤ w) :
    (n.factorial : ℝ) ≤ 2 ^ n * envelope w A := by
  let B (s : Finset (Fin n)) : Square ℂ n := Matrix.of fun i j ↦ if j ∈ s then 1 else A i j
  have h (s : Finset (Fin n)) : envelope w (B s) ≤ 2 ^ s.card * envelope w A := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show B ∅ = A by ext; simp [B]]
      simp
    | @insert j s hj ih =>
      have ht : envelope w (B (insert j s)) ≤ 2 * envelope w (B s) := by
        apply envelope_change hw j
        · intro r c hne
          simp [B, hne]
        · simpa [B, hj, norm_sub_rev (1 : ℂ)] using hc j
      rw [card_insert_of_notMem hj, pow_succ', mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have ht := (norm_le_envelope w (B univ)).trans (h univ)
  simpa [B, Matrix.permanent, Fintype.card_perm] using ht

end
end
end Sudoku
