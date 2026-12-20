module

public import Sudoku.LetterRows

/-! # Summing arbitrary letter multiplicities in one symbol -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset Real
noncomputable section
variable {m : ℕ} {I : Finset (Fin m)} {i : Fin m} {f : Fin m → ℝ} {R : Table m}

def total (I : Finset (Fin m)) (f : Fin m → ℝ) (R : Table m) :=
  ∑ v, soloProduct f I v * value R v

theorem split_total (hi : i ∉ I) (hf : ∀ y, 0 ≤ f y) (hR : ∀ k y, 0 ≤ R k y) :
    total (insert i I) f R ≤ total I f (scale R i f) +
      ∑ j ∈ I, ∑ y, total (I.erase j) (freeWeight f {y}) (scale (scale R i (pin y)) j (pin y)) := by
  unfold total
  conv_rhs =>
    rhs
    enter [2,j]
    rw [sum_comm]
  rw [sum_comm (s := I),← sum_add_distrib]
  apply sum_le_sum
  intro v _
  apply le_trans (mul_le_mul_of_nonneg_right (solo_split hi hf v)
    (show 0 ≤ value R v from prod_nonneg fun k _ ↦ hR k _))
  simp only [add_mul,sum_mul,scale_value]
  apply le_of_eq
  congr 1
  · ring
  · exact sum_congr rfl fun j _ ↦ sum_congr rfl fun y _ ↦ by ring

private theorem budget_step {B : ℝ} (n : ℕ) (hn : (n : ℝ) ≤ B) :
    √B * (2 * √B)^n + n * (2 * √B)^(n-1) ≤ (2 * √B)^(n+1) := by
  have hb := (Nat.cast_nonneg n).trans hn
  cases n with
  | zero => simp; linarith [sqrt_nonneg B]
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ _ (n+1),pow_succ]
    have ht := mul_le_mul_of_nonneg_right hn (show 0 ≤ (2 * √B)^n by positivity)
    have hs := mul_nonneg hb (show 0 ≤ (2 * √B)^n by positivity)
    nlinarith only [ht,hs,congrArg (· * (2 * √B)^n) (Real.sq_sqrt hb)]

theorem contraction {B : ℝ} (hf : ∀ y, 0 ≤ f y) (hR : ∀ k y, 0 ≤ R k y)
    (hb : (I.card : ℝ) + ∑ y, (f y)^2 ≤ B) :
    total I f R ≤ (2 * √B)^I.card * bill I R := by
  induction I using Finset.strongInductionOn generalizing f R with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp [total,soloProduct,solos,value,bill,rate,Fintype.prod_sum]
    let S := I.erase i
    have hn : i ∉ S := notMem_erase _ _
    have he : insert i S = I := insert_erase hi
    have hs : S ⊂ I := erase_ssubset hi
    have hc : I.card = S.card + 1 := by rw [← he,card_insert_of_notMem hn]
    rw [hc,Nat.cast_add,Nat.cast_one] at hb
    have hf2 : 0 ≤ ∑ y, (f y)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB : (S.card : ℝ) ≤ B := by linarith
    have hu : size f ≤ √B := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) S.card])
    have h1 : total S f (scale R i f) ≤ √B * (2 * √B)^S.card * bill I R := by
      apply (ih S hs hf (scale_nn hR i hf) (by linarith)).trans
      rw [mul_comm (√B),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (scale_bound hn hR f).trans
      rw [he]
      exact mul_le_mul_of_nonneg_right hu (bill_nn hR _)
    have h2 (j : Fin m) (hj : j ∈ S) :
        ∑ y, total (S.erase j) (freeWeight f {y}) (scale (scale R i (pin y)) j (pin y)) ≤
          (2 * √B)^(S.card-1) * bill I R := by
      have hp := pair_bill hn hj hR
      rw [he] at hp
      apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      rw [← card_erase_of_mem hj]
      apply ih _ (ssubset_trans (erase_ssubset hj) hs) (free_nonneg hf _)
        (scale_nn (scale_nn hR _ (pin_nonneg _)) _ (pin_nonneg _))
      have ht := free_squares f {y}
      rw [card_singleton,Nat.cast_one] at ht
      linarith [Nat.cast_le (α := ℝ) |>.mpr (card_le_card (erase_subset j S))]
    have ht := add_le_add h1 (sum_le_sum h2)
    rw [sum_const,nsmul_eq_mul,← mul_assoc,← add_mul] at ht
    have h := split_total hn hf hR
    rw [he] at h
    rw [hc]
    exact (h.trans ht).trans (mul_le_mul_of_nonneg_right (budget_step _ hB) (bill_nn hR _))

end
end
end Sudoku.Network.Letters
