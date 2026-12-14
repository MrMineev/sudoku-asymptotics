module

public import Sudoku.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A normalized complex average and an exact central-region / tail split -/

namespace Sudoku
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

def tableAverage (ζ : ℂ) (q : ℕ) (F : (Cell m → ℂ) → ℂ) : ℂ :=
  (m.factorial : ℂ) ^ (m ^ 2) / (m ^ 3).factorial *
    (∑ k : Cell m → Fin q, F (phase ζ k) * multinomialWeight (phase ζ k)) / (q : ℂ) ^ (m ^ 2)

private theorem cell_filter (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q) (x : Slots m → Cell m) :
    (∑ k : Cell m → Fin q, (∏ s, phase ζ k (x s)) / ∏ e, phase ζ k e ^ m) =
      if ∀ i, Fintype.card {s // x s = i} = m then (q : ℂ) ^ (m ^ 2) else 0 := by
  have hm := (Nat.le_self_pow (by decide : 3 ≠ 0) m).trans_lt hq
  unfold phase
  rw [frequency_filter hz hm ((card_slots m).trans_lt hq) x,
    show Fintype.card (Cell m) = m ^ 2 by simp [Cell, sq]]

theorem tableAverage_one (m : ℕ) (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q) :
    tableAverage (m := m) ζ q (fun _ ↦ 1) = 1 := by
  let e : Slots m ≃ Cell m × Fin m := Fintype.equivOfCardEq (by
    rw [card_slots]; simp [Cell, pow_succ])
  have hc := uniform_allocation_count e
  rw [card_slots, show Fintype.card (Cell m) = m ^ 2 by simp [Cell, sq], sum_boole] at hc
  have hexp (k : Cell m → Fin q) : multinomialWeight (phase ζ k) =
      ∑ x : Slots m → Cell m, (∏ s, phase ζ k (x s)) / ∏ i, phase ζ k i ^ m := by
    have ht := Fintype.prod_sum (fun (_ : Slots m) i ↦ phase ζ k i)
    rw [prod_const, card_univ, card_slots] at ht
    simp only [multinomialWeight, ht, div_eq_mul_inv, sum_mul]
  simp only [tableAverage, one_mul, hexp]
  rw [sum_comm]
  simp_rw [cell_filter hz hq]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_le _ |>.trans_lt hq).ne'
  have hn : ((m ^ 3).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc' := congrArg (Nat.cast : ℕ → ℂ) hc
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_id] at hc'
  field_simp
  exact (mul_comm _ _).trans hc'

def regionTail (ζ : ℂ) (q : ℕ) (R : Set (Cell m → ℂ)) : ℂ :=
  (m.factorial : ℂ) ^ (m ^ 2) *
    (∑ k : Cell m → Fin q, Rᶜ.indicator integrand (phase ζ k)) / (q : ℂ) ^ (m ^ 2)

theorem skeleton_comparison (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q)
    (R : Set (Cell m → ℂ))
    (hr : ∀ z a b, (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → (rescale z a b ∈ R ↔ z ∈ R))
    (hn : ∀ z ∈ R, blockAverage z ≠ 0) :
    (skeletonCount m : ℂ) =
      (skeletonMain m : ℂ) * tableAverage ζ q (R.indicator comparisonRatio) + regionTail ζ q R := by
  have hm : m ^ 2 < q := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simpa using hq
    exact (Nat.pow_le_pow_right h (by decide : 2 ≤ 3)).trans_lt hq
  have ht := balance_inversion hz hm
  rw [balance_prob, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.ofReal_natCast] at ht
  have hf := pow_ne_zero (m ^ 2) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) :
    (m.factorial : ℂ) ≠ 0)
  have hs (z) : integrand z = R.indicator integrand z + Rᶜ.indicator integrand z := by
    by_cases h : z ∈ R <;> simp [h]
  rw [(div_eq_iff hf).mp ht]
  conv_lhs => arg 1; arg 1; arg 2; ext k; rw [hs]
  rw [sum_add_distrib, region_comparison hz hq R hr hn, tableAverage, regionTail]
  ring

end
end
end Sudoku
