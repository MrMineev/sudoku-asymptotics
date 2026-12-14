module

public import Sudoku.Allocation
import Mathlib.Tactic.Ring

/-! # Root-of-unity projection of the multinomial onto prescribed margins -/

namespace Sudoku
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

abbrev Shifts (m q : ℕ) := Fin m → Fin q

def rescale (z : Cell m → ℂ) (a b : Fin m → ℂ) (e : Cell m) : ℂ :=
  z e * a e.1 * b e.2

def linePhase (ζ : ℂ) (a : Shifts m q) (i : Fin m) := ζ ^ (a i).val

def multinomialWeight (z : Cell m → ℂ) : ℂ :=
  (∑ e, z e) ^ (m ^ 3) / ∏ e, z e ^ m

theorem frequency_filter {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {d : ℕ} (hz : IsPrimitiveRoot ζ q) (hd : d < q) (hq : Fintype.card α < q)
    (x : α → β) :
    (∑ k : β → Fin q, (∏ s, ζ ^ (k (x s)).val) / ∏ i, (ζ ^ (k i).val) ^ d) =
      if ∀ i, Fintype.card {s // x s = i} = d then (q : ℂ) ^ Fintype.card β else 0 := by
  have hf (i) := (Fintype.card_subtype_le (fun s ↦ x s = i)).trans_lt hq
  have hc (a : β → ℂ) :
      (∏ s, a (x s)) / (∏ i, a i ^ d) =
        ∏ i, a i ^ Fintype.card {s // x s = i} / a i ^ d := by
    rw [prod_div_distrib, ← Fintype.prod_fiberwise x (fun s ↦ a (x s))]
    congr 1
    apply prod_congr rfl
    intro i _
    trans ∏ _s : {s // x s = i}, a i
    · exact prod_congr rfl fun s _ ↦ congrArg a s.property
    rw [prod_const, card_univ]
  simp_rw [fun k : β → Fin q ↦ hc (fun i ↦ ζ ^ (k i).val)]
  rw [← Fintype.prod_sum (fun i (k : Fin q) ↦
    (ζ ^ k.val) ^ Fintype.card {s // x s = i} / (ζ ^ k.val) ^ d)]
  simp_rw [fun i ↦ root_filter hz (hf i) hd]
  simp only [prod_ite_zero, mem_univ, forall_const, prod_const, card_univ]

private def character (x : Allocation m) (a : Fin m → ℂ) :=
  (∏ s, a (x s)) / ∏ i, a i ^ (m ^ 2)

private theorem character_sum (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q)
    (x : Allocation m) :
    ∑ a : Shifts m q, character x (linePhase ζ a) =
      if EqualMargins x then (q : ℂ) ^ m else 0 := by
  have hm : m ^ 2 < q := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simpa using hq
    exact (Nat.pow_le_pow_right h (by decide : 2 ≤ 3)).trans_lt hq
  unfold character linePhase
  rw [frequency_filter hz hm ((card_slots m).trans_lt hq) x, Fintype.card_fin]
  congr

theorem rescale_denominator (z : Cell m → ℂ) (a b : Fin m → ℂ) :
    (∏ e, rescale z a b e ^ m) =
      (∏ e, z e ^ m) * (∏ i, a i ^ (m ^ 2)) * ∏ j, b j ^ (m ^ 2) := by
  simp only [rescale, mul_pow, prod_mul_distrib]
  have ha : (∏ e : Cell m, a e.1 ^ m) = ∏ i, a i ^ (m ^ 2) := by
    rw [Fintype.prod_prod_type]
    simp [← pow_mul, sq]
  have hb : (∏ e : Cell m, b e.2 ^ m) = ∏ i, b i ^ (m ^ 2) := by
    rw [Fintype.prod_prod_type, prod_comm]
    simp [← pow_mul, sq]
  rw [ha, hb]

private theorem multinomial_expand (z : Cell m → ℂ) :
    (∑ e, z e) ^ (m ^ 3) = ∑ x : Allocation m, ∑ y : Allocation m, ∏ s, z (x s, y s) := by
  have h := Fintype.prod_sum (fun (_ : Slots m) (e : Cell m) ↦ z e)
  rw [prod_const, card_univ, card_slots,
    ← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Slots m) (fun _ ↦ Fin m)
      (fun _ ↦ Fin m)).symm (fun p ↦ ∏ s, z (p s)),
    Fintype.sum_prod_type (α₁ := Allocation m)] at h
  exact h

private theorem shifted_multinomial (z : Cell m → ℂ) (a b : Fin m → ℂ) :
    multinomialWeight (rescale z a b) =
      ∑ x : Allocation m, ∑ y : Allocation m,
        (∏ s, z (x s, y s)) / (∏ e, z e ^ m) * character x a * character y b := by
  rw [multinomialWeight, multinomial_expand, rescale_denominator]
  simp only [rescale, character, prod_mul_distrib, div_eq_mul_inv, mul_inv, sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem margin_projection (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q) (z : Cell m → ℂ) :
    (∑ a : Shifts m q, ∑ b : Shifts m q,
      multinomialWeight (rescale z (linePhase ζ a) (linePhase ζ b))) =
      ((q : ℂ) ^ m) ^ 2 * marginSum z / ∏ e, z e ^ m := by
  simp_rw [shifted_multinomial]
  simp_rw [sum_comm (γ := Shifts m q) (α := Allocation m)]
  simp only [← mul_sum, ← sum_mul, character_sum hz hq]
  rw [marginSum, mul_sum, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases hx : EqualMargins x
  · simp only [hx, ↓reduceIte, mul_sum, sum_mul]
    apply sum_congr rfl
    intro y _
    split <;> ring
  · simp [hx]

end
end
end Sudoku
