module

public import Sudoku.MinorExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging the exchange expansion

Keep the row-dependent shift in the linear term. It will cancel exactly
when paired with a direction whose rows sum to zero.
-/

namespace Sudoku
@[expose] public section
open Matrix Finset
noncomputable section
variable {n m : ℕ}

def shift (A : Square ℂ m) (i : Fin m) : ℂ := (∑ w, (A i w - 1) ^ 2) / m

def weightMinor (A : Square ℂ (n + 1)) (i v : Fin (n + 1)) : ℂ :=
  ((n + 1 : ℕ) : ℂ) * (minor A i v).permanent / A.permanent

def budget (E : Square ℂ m) (v : Fin m) : ℝ := colEnergy E v + 1 / m * energy E

theorem budget_nonneg (E : Square ℂ m) (v : Fin m) : 0 ≤ budget E v :=
  add_nonneg (colEnergy_nonneg E v) (mul_nonneg (by positivity) (energy_nonneg E))

theorem expand_row (A : Square ℂ (n + 1)) (i : Fin (n + 1)) :
    A.permanent = ∑ j, A i j * (minor A i j).permanent := by
  have h (j) : minor Aᵀ j i = (minor A i j)ᵀ := rfl
  simpa only [h, permanent_transpose, transpose_apply] using expand_column Aᵀ i

private theorem shift_bounds {A E : Square ℂ m} (ha : Controlled A (1 / 20) 0)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (i v : Fin m) :
    ‖A i v - 1 - shift A i‖ ≤ 1 ∧ ‖A i v - 1 - shift A i‖ ^ 2 ≤ 2 * budget E v ∧
    (m : ℝ) * ‖shift A i‖ ≤ rowEnergy E i := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hs : (m : ℝ) * ‖shift A i‖ = ‖∑ w, (A i w - 1) ^ 2‖ := by
    rw [shift, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hm.ne']
  have hu : ‖shift A i‖ ≤ 1 / 20 := by
    apply (mul_le_mul_iff_right₀ hm).mp
    rw [hs]
    apply norm_sum_fin_le
    intro w
    rw [norm_pow]
    nlinarith [ha.near i w, norm_nonneg (A i w - 1)]
  have hr : (m : ℝ) * ‖shift A i‖ ≤ rowEnergy E i := by
    rw [hs]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro w _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (he i w) 2
  have hg : rowEnergy E i ≤ energy E := single_le_sum (f := rowEnergy E)
    (fun k _ ↦ rowEnergy_nonneg E k) (mem_univ i)
  have hb : ‖shift A i‖ ≤ 1 / m * energy E := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]
    exact hr.trans hg
  have ht := norm_sub_le (A i v - 1) (shift A i)
  refine ⟨by linarith [ha.near i v], ?_, hr⟩
  unfold budget
  nlinarith [norm_nonneg (shift A i), pow_le_pow_left₀ (norm_nonneg _) ht 2,
    (pow_le_pow_left₀ (norm_nonneg _) (he i v) 2).trans (entry_sq_le E i v),
    sq_nonneg (‖A i v - 1‖ - ‖shift A i‖)]

private def discrepancy (A : Square ℂ (n + 1)) (i v w : Fin (n + 1)) : ℂ :=
  A i w * ((n : ℂ) * ((minor A i w).permanent / (minor A i v).permanent - 1) -
      (A i w - A i v))

private theorem discrepancy_sum {A : Square ℂ (n + 1)} (ha : Controlled A (1 / 20) 0)
    (i v : Fin (n + 1)) :
    (∑ w, discrepancy A i v w) * weightMinor A i v =
      ((n + 1 : ℕ) : ℂ) * (weightMinor A i v * (A i v - 1 - shift A i) -
        (n : ℂ) * (weightMinor A i v - 1)) := by
  have hp := permanent_ne_zero ha.near le_rfl
  have hv := permanent_ne_zero (ha.near.minor i v) le_rfl
  have hm : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hs := norm_le_zero_iff.mp (ha.rows i)
  have ht := hs
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sub_eq_zero] at ht
  have h (w) : discrepancy A i v w =
      (n : ℂ) * (A i w * (minor A i w).permanent) / (minor A i v).permanent -
      (n : ℂ) * A i w - ((A i w - 1) ^ 2 + (A i w - 1) - A i w * (A i v - 1)) := by
    unfold discrepancy
    ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, div_eq_mul_inv,
    ← expand_row A i, ht, weightMinor, shift]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem discrepancy_bound {A E : Square ℂ (n + 1)} (ha : Controlled A (1 / 20) 0)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (i v : Fin (n + 1)) :
    (n : ℝ) * ‖weightMinor A i v * (A i v - 1 - shift A i) -
        (n : ℂ) * (weightMinor A i v - 1)‖ ≤ 7200 * budget E v := by
  let M : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm : 1 ≤ M := by unfold M; exact_mod_cast Nat.succ_pos n
  have hm' : 0 < M := by linarith
  have hz : ‖weightMinor A i v‖ ≤ 3 := by
    have h : M * ‖weightMinor A i v - 1‖ ≤ 22 * (1 / 20) := normalized_minor ha le_rfl i v
    have h' := norm_le_norm_sub_add (weightMinor A i v) 1
    rw [norm_one] at h'
    linarith [le_mul_of_one_le_left (norm_nonneg (weightMinor A i v - 1)) hm]
  have hb (w) : (n : ℝ) * ‖discrepancy A i v w‖ ≤
      1200 * (budget E v + colEnergy E w) := by
    have ht := norm_le_norm_sub_add (A i w) 1
    rw [norm_one] at ht
    have hu : ‖A i w‖ ≤ 2 := by linarith [ha.near i w]
    rw [discrepancy, norm_mul, mul_left_comm]
    apply (mul_le_mul hu (minor_exchange ha he i v w) (by positivity) (by norm_num)).trans
    unfold budget
    exact le_of_eq (by ring)
  have hs : (n : ℝ) * ‖∑ w, discrepancy A i v w‖ ≤ 2400 * (M * budget E v) := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans
    rw [mul_sum]
    apply (sum_le_sum fun w _ ↦ hb w).trans
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ∑ w, colEnergy E w = energy E from sum_comm]
    have hg : energy E ≤ M * budget E v := by
      change energy E ≤ M * (colEnergy E v + 1 / M * energy E)
      rw [mul_add, ← mul_assoc, mul_one_div_cancel hm'.ne', one_mul]
      exact le_add_of_nonneg_left (mul_nonneg hm'.le (colEnergy_nonneg E v))
    change 1200 * (M * budget E v + energy E) ≤ _
    linarith
  apply (mul_le_mul_iff_right₀ hm').mp
  rw [mul_left_comm, show M = ‖((n + 1 : ℕ) : ℂ)‖ from (Complex.norm_natCast _).symm,
    ← norm_mul, ← discrepancy_sum ha, norm_mul, Complex.norm_natCast, ← mul_assoc]
  apply (mul_le_mul hs hz (norm_nonneg _) (by have := budget_nonneg E v; positivity)).trans
  unfold M
  exact le_of_eq (by ring)

private theorem invert_error {z d : ℂ} {b : ℝ} (hn : 0 < n) (hd : ‖d‖ ≤ 1)
    (hd' : ‖d‖ ^ 2 ≤ 2 * b) (hz : ‖z‖ ≤ 3)
    (he : (n : ℝ) * ‖z * d - (n : ℂ) * (z - 1)‖ ≤ 7200 * b) :
    (n : ℝ) * ‖(n : ℂ) * (z - 1) - d‖ ≤ 14406 * b := by
  let e := z * d - (n : ℂ) * (z - 1)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : (n : ℝ) * ‖z - 1‖ ≤ 3 * ‖d‖ + ‖e‖ := by
    rw [← Complex.norm_natCast, ← norm_mul, show (n : ℂ) * (z - 1) = z * d - e by
      unfold e; ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) le_rfl
  rw [show (n : ℂ) * (z - 1) - d = (z - 1) * d - e by unfold e; ring]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg _)).trans
  rw [norm_mul, mul_add, ← mul_assoc]
  change (n : ℝ) * ‖e‖ ≤ 7200 * b at he
  linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg d),
    mul_le_of_le_one_right (norm_nonneg e) hd, le_mul_of_one_le_left (norm_nonneg e) hn']

/-- The correction to the first-order term is constant across a row. -/
theorem normalized_expansion_bound {A E : Square ℂ (n + 1)} (hn : 0 < n)
    (ha : Controlled A (1 / 20) 0) (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖)
    (i v : Fin (n + 1)) :
    (n : ℝ) * ‖(n : ℂ) * (weightMinor A i v - 1) - (A i v - 1 - shift A i)‖ ≤
      14406 * budget E v := by
  obtain ⟨hd, hd', _⟩ := shift_bounds ha he i v
  apply invert_error hn hd hd' _ (discrepancy_bound ha he i v)
  have hm : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have h := norm_le_norm_sub_add (weightMinor A i v) 1
  rw [norm_one] at h
  have ht := normalized_minor ha le_rfl i v
  unfold weightMinor at *
  linarith [le_mul_of_one_le_left (norm_nonneg
    (((n + 1 : ℕ) : ℂ) * (minor A i v).permanent / A.permanent - 1)) hm]

/-- Entrywise minor estimate, without a row one-norm term. -/
theorem entrywise_minor {A E : Square ℂ (n + 1)} (hn : 0 < n)
    (ha : Controlled A (1 / 20) 0) (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖)
    (i v : Fin (n + 1)) :
    ((n + 1 : ℕ) : ℝ) ^ 2 * ‖weightMinor A i v - 1‖ ≤
      2 * (((n + 1 : ℕ) : ℝ) * ‖E i v‖ + rowEnergy E i) + 57624 * budget E v := by
  let M : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm : M ≤ 2 * (n : ℝ) := by
    unfold M
    rw [Nat.cast_succ]
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hm' : 0 ≤ M := Nat.cast_nonneg _
  let d := A i v - 1 - shift A i
  let e := (n : ℂ) * (weightMinor A i v - 1) - d
  have ht : (n : ℝ) * ‖weightMinor A i v - 1‖ ≤ ‖e‖ + (‖E i v‖ + ‖shift A i‖) := by
    rw [← Complex.norm_natCast, ← norm_mul]
    exact (norm_le_norm_sub_add _ d).trans
      (add_le_add le_rfl (norm_sub_le_of_le (he i v) le_rfl))
  have hu : (n : ℝ) * ‖e‖ ≤ 14406 * budget E v := normalized_expansion_bound hn ha he i v
  have hr : M * ‖shift A i‖ ≤ rowEnergy E i := (shift_bounds ha he i v).2.2
  change M ^ 2 * _ ≤ 2 * (M * _ + _) + _
  linarith [mul_le_mul_of_nonneg_left ht hm', mul_le_mul_of_nonneg_right hm (norm_nonneg e),
    mul_le_mul_of_nonneg_right hm (mul_nonneg hm' (norm_nonneg (weightMinor A i v - 1)))]

end
end
end Sudoku
