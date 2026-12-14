module

public import Sudoku.Minors
public import Sudoku.Weighted

/-! # Uniform flatness of permanents near the all-ones matrix

In the column expansion, divide all minors by the one deleting row zero.
Each other minor differs from this reference by a single row. Transposing
therefore lets us use the column estimate one dimension lower.
-/

namespace Sudoku
@[expose] public section
open Finset Matrix
noncomputable section
variable {n : ℕ} {δ : ℝ}

def Near (A : Square ℂ n) (δ : ℝ) : Prop := ∀ i j, ‖A i j - 1‖ ≤ δ

theorem Near.transpose {A : Square ℂ n} (h : Near A δ) : Near Aᵀ δ :=
  fun i j ↦ h j i

theorem Near.minor {A : Square ℂ (n + 1)} (h : Near A δ) (i j : Fin (n + 1)) :
    Near (Sudoku.minor A i j) δ := fun _ _ ↦ h _ _

def minorRatio (A : Square ℂ (n + 1)) (j i : Fin (n + 1)) : ℂ :=
  (minor A i j).permanent / (minor A 0 j).permanent

theorem normalized_expansion {A B : Square ℂ (n + 1)} {j : Fin (n + 1)}
    (h : ∀ r c, c ≠ j → A r c = B r c) :
    (∑ i, B i j * minorRatio A j i) = B.permanent / (minor A 0 j).permanent := by
  rw [expand_change h]
  simp only [minorRatio, div_eq_mul_inv, ← mul_assoc, ← sum_mul]

private def Stable (n : ℕ) (δ : ℝ) : Prop :=
  ∀ A : Square ℂ n, Near A δ → A.permanent ≠ 0 ∧
    ∀ B : Square ℂ n, Near B δ → ∀ j, (∀ r c, c ≠ j → A r c = B r c) →
      ‖B.permanent / A.permanent - 1‖ ≤ 3 * δ

private theorem minor_step (hd0 : 0 ≤ δ) (ih : Stable n δ)
    {A : Square ℂ (n + 1)} (ha : Near A δ) (j : Fin (n + 1)) :
    ∀ i, ‖minorRatio A j i - 1‖ ≤ 3 * δ := by
  intro i
  obtain rfl | h := eq_or_ne i 0
  · rw [minorRatio, div_self (ih _ (ha.minor 0 j)).1, sub_self, norm_zero]
    positivity
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
  have hs := (ih _ (ha.minor 0 j).transpose).2 _ (ha.minor r.succ j).transpose r
    (fun a b hb ↦ (minor_row_eq A r j hb a).symm)
  rw [permanent_transpose, permanent_transpose] at hs
  exact hs

private theorem stable (hd0 : 0 ≤ δ) (hd : δ ≤ 1 / 20) (n : ℕ) : Stable n δ := by
  induction n with
  | zero =>
    intro A _
    exact ⟨by rw [permanent_isEmpty]; exact one_ne_zero, fun _ _ j ↦ Fin.elim0 j⟩
  | succ n ih =>
    intro A ha
    have step (B : Square ℂ (n + 1)) (hb : Near B δ) (j : Fin (n + 1))
        (h : ∀ r c, c ≠ j → A r c = B r c) :
        A.permanent ≠ 0 ∧ ‖B.permanent / A.permanent - 1‖ ≤ 3 * δ := by
      have hs := weighted_ratio hd0 hd (fun i ↦ ha i j) (fun i ↦ hb i j)
        (minor_step hd0 ih ha j) (Nat.succ_pos _)
      rw [normalized_expansion (A := A) (B := A) (j := j) (fun _ _ _ ↦ rfl),
        normalized_expansion h, div_div_div_cancel_right₀ (ih _ (ha.minor 0 j)).1] at hs
      exact ⟨fun he ↦ hs.1 (by rw [he, zero_div]), hs.2⟩
    exact ⟨(step A ha 0 (fun _ _ _ ↦ rfl)).1, fun B hb j h ↦ (step B hb j h).2⟩

theorem permanent_ne_zero {A : Square ℂ n} (ha : Near A δ) (hd : δ ≤ 1 / 20) :
    A.permanent ≠ 0 := by
  cases n with
  | zero => rw [permanent_isEmpty]; exact one_ne_zero
  | succ n => exact (stable ((norm_nonneg _).trans (ha 0 0)) hd _ A ha).1

theorem column_flatness {A B : Square ℂ n} (ha : Near A δ) (hb : Near B δ)
    (hd : δ ≤ 1 / 20) (j : Fin n) (h : ∀ r c, c ≠ j → A r c = B r c) :
    ‖B.permanent / A.permanent - 1‖ ≤ 3 * δ :=
  (stable ((norm_nonneg _).trans (ha j j)) hd _ A ha).2 B hb j h

theorem row_flatness {A B : Square ℂ n} (ha : Near A δ) (hb : Near B δ)
    (hd : δ ≤ 1 / 20) (i : Fin n) (h : ∀ r c, r ≠ i → A r c = B r c) :
    ‖B.permanent / A.permanent - 1‖ ≤ 3 * δ := by
  simpa using column_flatness ha.transpose hb.transpose hd i (fun r c ↦ h c r)

theorem minor_flatness {A : Square ℂ (n + 1)} (ha : Near A δ) (hd : δ ≤ 1 / 20)
    (j i : Fin (n + 1)) : ‖minorRatio A j i - 1‖ ≤ 3 * δ :=
  have hd0 := (norm_nonneg _).trans (ha i j)
  minor_step hd0 (stable hd0 hd n) ha j i

end
end
end Sudoku
