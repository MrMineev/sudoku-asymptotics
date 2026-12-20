module

public import Sudoku.ExchangeError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Expansion of the ratio of two first minors -/

namespace Sudoku
@[expose] public section
open Matrix Finset Equiv
noncomputable section
variable {n m : ℕ}

def rowEnergy (E : Square ℂ m) (i : Fin m) : ℝ := ∑ j, ‖E i j‖ ^ 2
def colEnergy (E : Square ℂ m) (j : Fin m) : ℝ := ∑ i, ‖E i j‖ ^ 2

theorem colEnergy_nonneg (E : Square ℂ m) (j : Fin m) : 0 ≤ colEnergy E j :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem rowEnergy_nonneg (E : Square ℂ m) (i : Fin m) : 0 ≤ rowEnergy E i :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem energy_nonneg (E : Square ℂ m) : 0 ≤ energy E :=
  sum_nonneg fun i _ ↦ rowEnergy_nonneg E i

theorem entry_sq_le (E : Square ℂ m) (i j : Fin m) : ‖E i j‖ ^ 2 ≤ colEnergy E j :=
  single_le_sum (f := fun k ↦ ‖E k j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)

private theorem minor_indicator (A : Square ℂ (n + 1)) (i j : Fin (n + 1)) :
    (A.updateCol j (fun r ↦ if r = i then 1 else 0)).permanent = (minor A i j).permanent := by
  rw [expand_change (A := A) (j := j) (fun _ _ h ↦ (updateCol_ne h).symm)]
  simp [ite_mul]

theorem minor_permute (A : Square ℂ (n + 1)) (σ : Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    (minor (A.submatrix id σ) i j).permanent = (minor A i (σ j)).permanent := by
  rw [← minor_indicator, ← minor_indicator, ← permanent_permute_rows σ (A.updateCol _ _)]
  congr 1
  ext r c
  simp [updateCol_apply]

private def skip (i : Fin (n + 1)) (k : Fin n) := swap 0 i k.succ

private theorem skip_ne (i : Fin (n + 1)) (k : Fin n) : skip i k ≠ i :=
  fun e ↦ k.succ_ne_zero ((swap 0 i).injective (e.trans (swap_apply_left 0 i).symm))

private theorem skip_sum_le {f : Fin (n + 1) → ℝ} (hf : ∀ i, 0 ≤ f i) (i : Fin (n + 1)) :
    ∑ k, f (skip i k) ≤ ∑ k, f k := by
  rw [← Equiv.sum_comp (swap 0 i) f, Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (hf _)

private theorem average_sq (q : Fin n → ℝ) (hn : 0 < n) :
    (2 / (n : ℝ) * ∑ i, q i) ^ 2 ≤ 8 / ((n : ℝ) + 1) * ∑ i, q i ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by positivity
  have hs : 0 ≤ ∑ i, q i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [mul_pow, div_pow]
  apply (mul_le_mul_of_nonneg_left (sum_sq_bound q) (by positivity : 0 ≤ 2 ^ 2 / (n : ℝ) ^ 2)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hs
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem cost_sq {A E : Square ℂ (n + 1)} (ha : Controlled A (1 / 20) 0)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (i v : Fin (n + 1)) (k j : Fin n) :
    residualCost (minor A i v) k j ^ 2 ≤ 3 * (‖E (skip i k) v‖ ^ 2 +
      ‖E (skip i k) (skip v j)‖ ^ 2 + 8 / ((n + 1 : ℕ) : ℝ) * rowEnergy E (skip i k)) := by
  let M := minor A i v
  have h₁ : ‖∑ l, (M k l - 1)‖ ≤ ‖E (skip i k) v‖ := by
    change ‖∑ l : Fin n, (A (skip i k) (swap 0 v l.succ) - 1)‖ ≤ _
    rw [sum_delete (fun l ↦ A (skip i k) l - 1), norm_le_zero_iff.mp (ha.rows _),
      zero_sub, norm_neg]
    exact he _ _
  have h₂ : ‖M k j - 1‖ ≤ ‖E (skip i k) (skip v j)‖ := he _ _
  have h₃ : (2 / (n : ℝ) * ∑ l, ‖M k l - 1‖) ^ 2 ≤
      8 / ((n + 1 : ℕ) : ℝ) * rowEnergy E (skip i k) := by
    rw [Nat.cast_succ]
    apply (average_sq (fun l ↦ ‖M k l - 1‖) (Fin.pos k)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (skip_sum_le (f := fun l ↦ ‖E (skip i k) l‖ ^ 2) (fun _ ↦ sq_nonneg _) v)
    exact sum_le_sum fun _ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (he _ _) 2
  have h (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  unfold residualCost
  exact (h _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)) h₃)
      (by norm_num))

theorem minor_exchange {A E : Square ℂ (n + 1)} (ha : Controlled A (1 / 20) 0)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (i v w : Fin (n + 1)) :
    (n : ℝ) * ‖(n : ℂ) * ((minor A i w).permanent / (minor A i v).permanent - 1) -
      (A i w - A i v)‖ ≤ 600 * (colEnergy E v + colEnergy E w +
        1 / ((n + 1 : ℕ) : ℝ) * energy E) := by
  have hv := colEnergy_nonneg E v
  have hw := colEnergy_nonneg E w
  have hg := energy_nonneg E
  by_cases h : w = v
  · subst w
    rw [div_self (permanent_ne_zero (ha.near.minor i v) le_rfl)]
    simp only [sub_self, mul_zero, norm_zero]
    positivity
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero
    (show swap 0 v w ≠ 0 by simpa [swap_apply_eq_iff] using h)
  have hwj : skip v j = w := by simp [skip, hj]
  let M := minor A i v
  let B := minor (A.submatrix id (swap v w)) i v
  have hb : ∀ r c, c ≠ j → M r c = B r c := by
    intro r c hc
    have hn : skip v c ≠ w := by
      rw [← hwj]
      exact fun e ↦ hc (Fin.succ_injective _ ((swap 0 v).injective e))
    change A (skip i r) (skip v c) = A (skip i r) (swap v w (skip v c))
    rw [swap_apply_of_ne_of_ne (skip_ne _ _) hn]
  have hM (k) : M k j = A (skip i k) w := congrArg (A (skip i k)) hwj
  have hB (k) : B k j = A (skip i k) v := by
    change A (skip i k) (swap v w (skip v j)) = _
    rw [hwj, swap_apply_right]
  have hd (k) : ‖B k j - M k j‖ ≤ residualCost M k j := by
    unfold residualCost
    have hr : ∑ l, (M k l - 1) = -(A (skip i k) v - 1) := by
      change ∑ l : Fin n, (A (skip i k) (swap 0 v l.succ) - 1) = _
      rw [sum_delete (fun l ↦ A (skip i k) l - 1), norm_le_zero_iff.mp (ha.rows _), zero_sub]
    rw [hr, norm_neg, hB, ← sub_sub_sub_cancel_right (A _ v) (M k j) 1]
    exact (norm_sub_le _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)))
  have hc := ha.minor i v
  rw [zero_add] at hc
  have ht := exchange_error (A := M) hc j hb hd
  have hs (l) : ∑ k, (A (skip i k) l - 1) = -(A i l - 1) := by
    unfold skip
    rw [sum_delete (fun k ↦ A k l - 1), norm_le_zero_iff.mp (ha.cols l), zero_sub]
  have hd' : ∑ k, (B k j - M k j) = A i w - A i v := by
    simp_rw [hB, hM, ← sub_sub_sub_cancel_right (A _ v) (A _ w) 1]
    rw [sum_sub_distrib, hs, hs]
    ring
  rw [hd', show B.permanent = (minor A i w).permanent by
    unfold B; rw [minor_permute, swap_apply_left]] at ht
  simp only [hM, hs, norm_neg] at ht
  apply ht.trans
  have hq := sum_le_sum (s := univ) fun k _ ↦ cost_sq ha he i v k j
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, hwj] at hq
  have hj' (l) : ∑ k, ‖E (skip i k) l‖ ^ 2 ≤ colEnergy E l :=
    skip_sum_le (f := fun k ↦ ‖E k l‖ ^ 2) (fun _ ↦ sq_nonneg _) i
  have hg' : (∑ k, rowEnergy E (skip i k)) ≤ energy E := skip_sum_le (rowEnergy_nonneg E) i
  have ha' (l) := (pow_le_pow_left₀ (norm_nonneg _) (he i l) 2).trans (entry_sq_le E i l)
  have he' : ‖A i w - A i v‖ ^ 2 ≤ 2 * (colEnergy E v + colEnergy E w) := by
    rw [← sub_sub_sub_cancel_right (A i w) (A i v) 1]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (A i w - 1) (A i v - 1)) 2,
      sq_nonneg (‖A i w - 1‖ - ‖A i v - 1‖), ha' v, ha' w]
  unfold M
  have hb' := mul_le_mul_of_nonneg_left hg' (show 0 ≤ 8 / ((n + 1 : ℕ) : ℝ) by positivity)
  simp only [div_eq_mul_inv] at hq hb' ⊢
  linarith only [hq, hj' v, hj' w, ha' w, he', hv, hw, hb']

end
end
end Sudoku
