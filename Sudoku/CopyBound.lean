module

public import Sudoku.CopySwitch

/-! # Counting-measure cost of the row form -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset Real SymbolAction
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem copies_count (S : Positions m) (x : X m) :
    Fintype.card (X m) * (∏ r, m.descFactorial (occ S x r)) =
      (copies S x).card * (m^2).descFactorial S.card := by
  induction S using Finset.induction_on with
  | empty => simp [occ,copies]
  | @insert i S hi ih =>
    have he : ∏ r, m.descFactorial (occ (insert i S) x r) =
        (m - occ S x (x.val i)) * ∏ r, m.descFactorial (occ S x r) := by
      rw [← mul_prod_erase _ _ (mem_univ (x.val i)),
        ← mul_prod_erase _ (fun r ↦ m.descFactorial (occ S x r)) (mem_univ (x.val i)),
        ← mul_assoc]
      congr 1
      · simp [occ,filter_insert,hi,Nat.descFactorial_succ]
      · apply prod_congr rfl
        intro r hr
        simp [occ,filter_insert,(mem_erase.mp hr).1.symm]
    rw [he,mul_left_comm,ih,← mul_assoc,mul_comm _ (copies S x).card,copies_step hi,
      card_insert_of_notMem hi,Nat.descFactorial_succ]
    ring

theorem falling_lower {t : ℕ} (ht : t ≤ m) :
    (m : ℝ)^t ≤ m.descFactorial t * exp 1 ^ t := by
  have he := factorial_ratio ht
  rw [← Nat.factorial_mul_descFactorial ht,Nat.cast_mul,mul_assoc] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem copies_lower (hm : 0 < m) (S : Positions m) (x : X m) :
    (Fintype.card (X m) : ℝ) ≤ (m * exp 1)^S.card * (copies S x).card := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (copies_count S x)
  push_cast at he
  have hl : (m : ℝ)^S.card ≤
      (∏ r, (m.descFactorial (occ S x r) : ℝ)) * exp 1 ^ S.card := by
    have h := prod_le_prod₀ (s := univ) (fun r _ ↦ by positivity)
      (fun r _ ↦ falling_lower (occ_le S x r))
    rwa [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,occ_sum] at h
  have hu : ((m^2).descFactorial S.card : ℝ) ≤ ((m : ℝ)^2)^S.card := by
    exact_mod_cast Nat.descFactorial_le_pow (m^2) S.card
  apply le_of_mul_le_mul_right _ (show 0 < (m : ℝ)^S.card by positivity)
  apply (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
  rw [← mul_assoc,he]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    (by positivity)).trans
  rw [mul_pow,← pow_mul,mul_comm 2,pow_mul]
  exact le_of_eq (by ring)

theorem row_cost_bound (d : Fin m) (p : Mask m) :
    rowCost d p ≤ (m * exp 1)^markCount p * ∏ i, projectedNorm (p i) := by
  rw [markCount,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ ↦ sqrt_nonneg _)
  exact fun i _ ↦ grouped_bound d (p i) (by positivity) (copies_lower (Fin.pos d) _)

end
end
end Sudoku.Network.Letters
