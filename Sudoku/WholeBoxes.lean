module

public import Sudoku.RectanglePairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Labelled rectangles with two variable sides, made of whole boxes

Each box is a bijection from symbols to local positions. Thus a row repeats
a symbol exactly when two boxes in its band give that symbol the same first
coordinate. The second coordinates test columns in precisely the same way.
-/

namespace Sudoku.Whole
@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
variable {m l k : ℕ}

abbrev Grid (m l k : ℕ) := Fin l → Fin k → Box m

def Valid (a : Grid m l k) : Prop :=
  (∀ i s, Function.Injective fun j ↦ (a i j s).1) ∧
  (∀ j s, Function.Injective fun i ↦ (a i j s).2)

def count (m l k : ℕ) := Fintype.card {a : Grid m l k // Valid a}

abbrev Lines (m l k : ℕ) := Fin l → Rect.Lists m k
abbrev Pair (m l k : ℕ) := Lines m l k × Lines m k l

def Compatible (p : Pair m l k) :=
  ∀ i j, Orthogonal ((p.1 i).val j) ((p.2 j).val i)

def pairing (m l k : ℕ) : {p : Pair m l k // Compatible p} ≃ {a : Grid m l k // Valid a} where
  toFun p := ⟨fun i j ↦ boxOf (p.property i j),
    fun i ↦ (p.val.1 i).property, fun j ↦ (p.val.2 j).property⟩
  invFun a := ⟨(fun i ↦ ⟨fun j ↦ xWord (a.val i j), a.property.1 i⟩,
    fun j ↦ ⟨fun i ↦ yWord (a.val i j), a.property.2 j⟩), fun i j ↦ orthogonal_box (a.val i j)⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ Equiv.ext fun _ ↦ rfl)

def Q (m l k : ℕ) : ℝ :=
  𝔼 p : Pair m l k, ∏ i, ∏ j, (1 + centred ((p.1 i).val j) ((p.2 j).val i))

theorem Q_eq (m l k : ℕ) :
    Q m l k = (count m l k : ℝ) * scale m ^ (l*k) /
      ((Rect.T m k : ℝ)^l * (Rect.T m l : ℝ)^k) := by
  have he (p : Pair m l k) :
      (∏ i, ∏ j, (1 + centred ((p.1 i).val j) ((p.2 j).val i))) =
        if Compatible p then scale m ^ (l*k) else 0 := by
    simp only [one_add_centred,prod_ite_zero,mem_univ,forall_const,prod_const,card_univ,
      Fintype.card_fin,Compatible,← pow_mul,Nat.mul_comm k l]
    congr 1
  have hc : Fintype.card (Pair m l k) = Rect.T m k ^ l * Rect.T m l ^ k := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rfl
  simp only [Q,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,he,← sum_filter,
    sum_const,nsmul_eq_mul,← Fintype.card_subtype,Fintype.card_congr (pairing m l k),hc,
    div_eq_inv_mul,count]
  push_cast
  rfl

def prediction (m l k : ℕ) (t : ℕ → ℝ) : ℝ :=
  ((m^2).factorial : ℝ)^(l*k) *
    (t k / (Fintype.card (X m) : ℝ)^k)^l * (t l / (Fintype.card (X m) : ℝ)^l)^k

def mainTerm (m l k : ℕ) := prediction m l k (fun j ↦ Rect.approx m j 0)

theorem prediction_eq (m l k : ℕ) (t : ℕ → ℝ) :
    prediction m l k t = (t k ^ l * t l ^ k) / scale m ^ (l*k) := by
  have hf : ((m.factorial : ℝ)^m) ≠ 0 := pow_ne_zero _ (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hx : (Fintype.card (X m) : ℝ) * (m.factorial : ℝ)^m = (m^2).factorial := by
    exact_mod_cast card_words m
  rw [prediction,Rect.box_scale,← hx,mul_pow,div_pow,div_pow,div_pow,
    ← pow_mul,← pow_mul,Nat.mul_comm k l]
  have hn : (Fintype.card (X m) : ℝ) ≠ 0 :=
    left_ne_zero_of_mul (hx.trans_ne (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne')
  field_simp
  rw [pow_mul]
  ring

theorem count_eq [NeZero m] (hl : l ≤ m) (hk : k ≤ m) :
    (count m l k : ℝ) = prediction m l k (fun j ↦ Rect.T m j) * Q m l k := by
  have ht (j : ℕ) (h : j ≤ m) : (Rect.T m j : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Rect.T_pos h)).ne'
  have hs : scale m ≠ 0 := by unfold scale; positivity
  rw [prediction_eq,Q_eq]
  have := ht k hk
  have := ht l hl
  field_simp

end
end
end Sudoku.Whole
