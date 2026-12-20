module

public import Sudoku.ProductPeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact one-cell moments before aliasing

The centred moments are finite differences of falling factorials.
Their two-step recurrence makes the cancellation of first powers explicit.
-/

namespace Sudoku.Mesh
@[expose] public section
open Finset
noncomputable section
variable {m q a n : ℕ} {ζ : ℂ}

theorem cell_power (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (ha : m^2 + a < q) :
    cellAverage ζ q m (fun w ↦ w ^ a) = (m.descFactorial a : ℂ) / (m : ℂ)^a := by
  have hmq : m < q := by nlinarith
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he (j : Fin (m^2+1)) :
      (∑ k : Fin q, (ζ ^ k.val) ^ a *
        (coefficient m j.val * ((ζ ^ k.val) ^ j.val / (ζ ^ k.val) ^ m))) =
        coefficient m j.val * (if j.val + a = m then (q : ℂ) else 0) := by
    rw [← root_filter hz (show j.val + a < q by omega) hmq, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  simp only [cellAverage, poissonWeight, mul_sum]
  rw [sum_comm]
  simp_rw [he]
  by_cases h : a ≤ m
  · let j : Fin (m^2+1) := ⟨m-a, by have : m ≤ m^2 := by nlinarith
                                    omega⟩
    rw [sum_eq_single j, show j.val + a = m from Nat.sub_add_cancel h, ite_eq_left rfl,
      mul_div_cancel_right₀ _ hq]
    · have hf := congrArg (Nat.cast : ℕ → ℂ) (Nat.factorial_mul_descFactorial h)
      rw [Nat.cast_mul] at hf
      have hp : ((m-a).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [coefficient, ← hf, show j.val = m-a from rfl,
        show (m : ℂ)^m = (m : ℂ)^(m-a) * (m : ℂ)^a by rw [← pow_add,Nat.sub_add_cancel h]]
      field_simp
    · intro i _ hi
      rw [ite_eq_right (show i.val + a ≠ m by
        intro ht; apply hi; apply Fin.ext; change i.val = m-a; omega), mul_zero]
    · simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_div,
      sum_eq_zero, zero_div]
    intro i _
    rw [ite_eq_right (show i.val + a ≠ m by omega), mul_zero]

def mixed (ζ : ℂ) (q m a n : ℕ) :=
  cellAverage ζ q m (fun w ↦ w ^ a * (w - 1) ^ n)

def moment (ζ : ℂ) (q m n : ℕ) := cellAverage ζ q m (fun w ↦ (w - 1) ^ n)

theorem mixed_step (ζ : ℂ) (q m a n : ℕ) :
    mixed ζ q m a (n+1) = mixed ζ q m (a+1) n - mixed ζ q m a n := by
  unfold mixed cellAverage
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

theorem mixed_zero (ζ : ℂ) (q m n : ℕ) : mixed ζ q m 0 n = moment ζ q m n := by
  simp [mixed, moment]

private theorem first_difference (hm : 0 < m) (hz : IsPrimitiveRoot ζ q)
    (ha : m^2 + a + 1 < q) :
    (m : ℂ) * mixed ζ q m a 1 = -(a : ℂ) * mixed ζ q m a 0 := by
  rw [mixed_step ζ q m a 0]
  simp only [mixed, pow_zero, mul_one, cell_power hm hz (show m^2+(a+1)<q by omega),
    cell_power hm hz (show m^2+a<q by omega), Nat.descFactorial_succ, Nat.cast_mul]
  by_cases h : a ≤ m
  · rw [Nat.cast_sub h, pow_succ]
    have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
    ring
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show m < a by omega)]

theorem mixed_difference (hm : 0 < m) (hz : IsPrimitiveRoot ζ q)
    (ha : m^2 + a + n + 1 < q) :
    (m : ℂ) * mixed ζ q m a (n+1) =
      -(a : ℂ) * mixed ζ q m a n - n * mixed ζ q m (a+1) (n-1) := by
  induction n generalizing a with
  | zero => simpa using first_difference hm hz ha
  | succ n ih =>
    rw [mixed_step ζ q m a (n+1), mul_sub, ih (a := a+1) (by omega), ih (a := a) (by omega),
      Nat.add_sub_cancel, mixed_step ζ q m a n]
    push_cast
    cases n with
    | zero => simp; ring
    | succ n =>
      rw [Nat.add_sub_cancel]
      have he := mixed_step ζ q m (a+1) n
      push_cast
      rw [← sub_eq_zero]
      linear_combination ((n : ℂ) + 1) * he

theorem moment_zero (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) :
    moment ζ q m 0 = 1 := by
  simpa [moment] using cell_power hm hz (a := 0) (by omega)

theorem moment_one (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : m^2 + 1 < q) :
    moment ζ q m 1 = 0 := by
  have h := first_difference hm hz (a := 0) (by omega)
  rw [mixed_zero, Nat.cast_zero, neg_zero, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

theorem moment_step (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : m^2 + n + 2 < q) :
    (m : ℂ) * moment ζ q m (n+2) =
      -((n : ℂ) + 1) * (moment ζ q m (n+1) + moment ζ q m n) := by
  have h := mixed_difference hm hz (a := 0) (n := n+1) (by omega)
  rw [mixed_zero, Nat.add_sub_cancel, eq_add_of_sub_eq
    (mixed_step ζ q m 0 n).symm, mixed_zero, mixed_zero] at h
  rw [h]
  push_cast
  ring

theorem moment_bound (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : m^2 + n < q) :
    ‖moment ζ q m n‖ * (m : ℝ)^((n+1)/2) ≤ 2^n * n.factorial := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [moment_zero hm hz hq]
    | 1 => simp [moment_one hm hz hq]
    | n+2 =>
      have h := congrArg norm (moment_step hm hz (n := n) (by omega))
      rw [norm_mul, Complex.norm_natCast, norm_mul, norm_neg, ← Nat.cast_add_one,
        Complex.norm_natCast] at h
      have hp : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have ha := ih n (by omega) (by omega)
      have hb := ih (n+1) (by omega) (by omega)
      have hc : ‖moment ζ q m (n+1)‖ * (m : ℝ)^((n+1)/2) ≤ 2^(n+1) * (n+1).factorial :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by omega))
          (norm_nonneg _)) hb
      rw [show (n+2+1)/2 = (n+1)/2 + 1 by omega, pow_succ', ← mul_assoc,
        mul_comm _ (m : ℝ), h, mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (norm_add_le _ _) (by positivity)) (Nat.cast_nonneg (n+1)))
      rw [add_mul]
      apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hc ha) (Nat.cast_nonneg (n+1)))
      rw [Nat.factorial_succ (n+1), Nat.factorial_succ, pow_succ (2 : ℝ) (n+1),
        pow_succ (2 : ℝ) n]
      push_cast
      ring_nf
      gcongr <;> norm_num

end
end
end Sudoku.Mesh
