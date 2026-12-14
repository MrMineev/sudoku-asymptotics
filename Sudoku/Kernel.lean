module

public import Sudoku.Sampling
import Mathlib.Tactic.FieldSimp

/-! # The orthogonality kernel of one box -/

namespace Sudoku
@[expose] public section
open Finset
open scoped Classical
noncomputable section

variable {m : ℕ}

def Orthogonal (x y : X m) : Prop :=
  Function.Bijective fun s ↦ (x.val s, y.val s)

def boxOf {x y : X m} (h : Orthogonal x y) : Box m :=
  Equiv.ofBijective _ h

theorem orthogonal_box (e : Box m) : Orthogonal (xWord e) (yWord e) := e.bijective

theorem orthogonal_comm (x y : X m) : Orthogonal x y ↔ Orthogonal y x := by
  constructor <;> intro h <;>
    exact ((boxOf h).trans (Equiv.prodComm _ _)).bijective

def neighbourEquiv (x : X m) : {y // Orthogonal x y} ≃ {e : Box m // xWord e = x} where
  toFun y := ⟨boxOf y.property, rfl⟩
  invFun e := ⟨yWord e.val, by simpa only [e.property] using orthogonal_box e.val⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e, rfl⟩
    exact Subtype.ext (Equiv.ext fun _ ↦ rfl)

theorem degree (x : X m) :
    (univ.filter (Orthogonal x)).card = m.factorial ^ m := by
  rw [← Fintype.card_subtype, Fintype.card_congr (neighbourEquiv x), card_completions]

/-- Conditional probability of the column word `y` given the row word `x`. -/
def K (x y : X m) : ℝ := if Orthogonal x y then 1 / (m.factorial : ℝ) ^ m else 0

theorem K_symm (x y : X m) : K x y = K y x := by
  simp only [K, orthogonal_comm x y]

theorem sum_K (x : X m) : ∑ y, K x y = 1 := by
  have hf : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  simp only [K, ← sum_filter, sum_const, nsmul_eq_mul, degree, Nat.cast_pow]
  field_simp

/-- The density of a coupled pair relative to two independent words, minus one. -/
def centred (x y : X m) : ℝ := Fintype.card (X m) * K x y - 1

theorem centred_symm (x y : X m) : centred x y = centred y x := by
  rw [centred, centred, K_symm]

theorem sum_centred (x : X m) : ∑ y, centred x y = 0 := by
  simp [centred, sum_sub_distrib, ← mul_sum, sum_K]

def scale (m : ℕ) : ℝ := ((m ^ 2).factorial : ℝ) / ((m.factorial : ℝ) ^ m) ^ 2

theorem one_add_centred (x y : X m) :
    1 + centred x y = if Orthogonal x y then scale m else 0 := by
  have hf : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  rw [centred, K, scale, ← card_words]
  push_cast
  split_ifs
  · field_simp
    ring
  · simp

end
end
end Sudoku
