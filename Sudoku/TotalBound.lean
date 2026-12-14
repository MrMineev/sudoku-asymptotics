module

public import Sudoku.DeletionCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform absolute mesh bound, by induction on the side length -/

namespace Sudoku.Mesh
@[expose] public section
open Real Filter Finset
open scoped Classical
noncomputable section
variable {m n q : ℕ} {ζ : ℂ}

def allowance (B : ℝ) (q m : ℕ) := (B + 2 * log q) * m

private theorem interior [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 10^12 ≤ m)
    (hl : log m ≤ (1/256 : ℝ) * m) (hq : 16*m^2 ≤ q) :
    total ζ q m ≤ exterior ζ q m tolerance +
      mass m ^ (m^2) * exp (allowance 401000000000 q m) := by
  have hm' : 20000000000 ≤ m := by omega
  have hmR : (10 : ℝ)^12 ≤ m := by exact_mod_cast hm
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq' : 4*m < q := by have := Nat.le_self_pow (by decide : 2 ≠ 0) m; omega
  have hd : 6 * (tolerance + 16 / q) ≤ (1 / 10000000000 : ℝ) ^ 2 := by
    have he : (16 : ℝ)*m^2 ≤ q := by exact_mod_cast hq
    have ht : (10 : ℝ)^24 ≤ q := by nlinarith
    unfold tolerance
    field_simp; linarith
  have ht : log m + 1 ≤ tilt m 1 := by unfold tilt; linarith
  have hb := close_sum hz hm' hq (by norm_num : (0 : ℝ) ≤ 1) hd (∅ : Set (Cell m → ℂ))
    (K := 0) (fun _ _ _ _ ↦ Nat.zero_le _)
  simp only [Set.compl_empty, Set.univ_inter, Nat.cast_zero, zero_mul, sub_zero] at hb
  have hc := pow_le_pow_left₀ (cost_nonneg ζ q m 1) (cost_bound hz hm' hq' ht) (m^2)
  have hf := hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (exp_pos _).le)
    (sq_nonneg _))
  have he (w : Cell m → ℂ) : ‖integrand w‖ =
      {z | ¬Close z tolerance}.indicator (fun z ↦ ‖integrand z‖) w +
      {z | Close z tolerance}.indicator (fun z ↦ ‖integrand z‖) w := by
    by_cases h : Close w tolerance <;> simp [h]
  unfold total exterior average
  conv_lhs => arg 1; arg 2; ext k; change ‖integrand (phase ζ k)‖; rw [he]
  rw [sum_add_distrib, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  apply hf.trans
  have heq : ((q : ℝ) ^ m) ^ 2 = exp (2 * log q * m) := by
    rw [show 2 * log q * m = 2 * ((m : ℝ) * log q) by ring,
      show (2 : ℝ) = ↑(2 : ℕ) by norm_num, exp_nat_mul, exp_nat_mul, exp_log hqp]
  have hm0 : 0 < m := by omega
  rw [heq, mul_pow, mul_pow (mass m), ← exp_nat_mul, Nat.cast_pow,
    show (4 : ℝ)^m = exp (m * log 4) by rw [exp_nat_mul, exp_log (by norm_num)],
    show (m : ℝ)^2 * (700000001 / m) = 700000001 * m by field_simp]
  have ha : exp (2 * log q * m) * exp (400000000000 * m) * exp (m * log 4) *
      exp (700000001 * m) ≤ exp (allowance 401000000000 q m) := by
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp, allowance]
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
      (Nat.cast_nonneg (α := ℝ) m)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (pow_nonneg (mass_pos hm0).le _)) (by positivity))
  exact le_of_eq (by ring)

theorem exterior_induct [NeZero q] (hz : IsPrimitiveRoot ζ q) (n : ℕ)
    (hc : ((n+2 : ℕ) : ℝ)^4 * exp (-((n+2 : ℕ) : ℝ)^2 * gain) * mass n ^ (n^2) ≤
      mass (n+2) ^ ((n+2)^2) * exp (-((n+2 : ℕ) : ℝ)^2 * gain / 2))
    {B : ℝ} (h : total ζ q n ≤ mass n ^ (n^2) * exp (allowance B q n)) :
    exterior ζ q (n+2) tolerance ≤ mass (n+2) ^ ((n+2)^2) *
      exp (-((n+2 : ℕ) : ℝ)^2 * gain / 2 + allowance B q n) := by
  have ht := exterior_step hz (by unfold tolerance; positivity : 0 ≤ tolerance / 4) n
  rw [show 4 * (tolerance / 4) = tolerance by ring] at ht
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [← mul_assoc, exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (exp_pos _).le

theorem total_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ m q : ℕ, 0 < m → 16*m^2 ≤ q →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ q →
      total ζ q m ≤ mass m ^ (m^2) * exp (allowance B q m) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (deletion_cost.and (log_small (by norm_num : (0 : ℝ) < 1/256)))
  let B := 10^25 + 3 * (M : ℝ)^2
  have hb : 401000000002 ≤ B := by unfold B; linarith [sq_nonneg (M : ℝ)]
  refine ⟨B,by linarith,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro q hm hq ζ hz
    have hqp : 0 < q := lt_of_lt_of_le (by positivity) hq
    let _ : NeZero q := ⟨hqp.ne'⟩
    have hl := log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hqp)
    have hp := mass_pos hm
    by_cases hs : m < M ∨ m < 10^12
    · apply (total_le_one hz m).trans
      have ht : 1 ≤ mass m ^ (m^2) * exp ((m : ℝ)^2 * log (3*m)) := by
        have hu := one_le_pow₀ (mass_lower hm) (n := m^2)
        rw [mul_comm, mul_pow] at hu
        rw [← Nat.cast_pow, exp_nat_mul, exp_log (by positivity)]
        exact hu
      apply ht.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp, allowance, sq, mul_assoc, mul_comm (m : ℝ)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < 3*m)) (Nat.cast_nonneg (α := ℝ) m)
      rcases hs with hs|hs
      · have hu : (m : ℝ) < M := by exact_mod_cast hs
        unfold B; nlinarith
      · have hu : (m : ℝ) < 10^12 := by exact_mod_cast hs
        unfold B; nlinarith [sq_nonneg (M : ℝ)]
    push Not at hs
    obtain ⟨n,rfl⟩ : ∃ n, m = n + 2 := ⟨m-2,by omega⟩
    obtain ⟨hc,ht⟩ := hM _ hs.1
    have hn : 16*n^2 ≤ q := by apply le_trans _ hq; gcongr; omega
    have hh := exterior_induct hz n (hc n rfl) (ih n (by omega) q (by omega) hn ζ hz)
    apply (interior hz hs.2 ht hq).trans
    apply (add_le_add hh le_rfl).trans
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hmR : (1 : ℝ) ≤ ↑(n+2 : ℕ) := by exact_mod_cast hm
    have hu : allowance 401000000000 q (n+2) ≤ allowance B q (n+2) - 1 := by
      unfold allowance
      linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (n+2))]
    have hv : -((n+2 : ℕ) : ℝ)^2 * gain / 2 + allowance B q n ≤ allowance B q (n+2) - 1 := by
      unfold allowance
      push_cast
      linarith [mul_nonneg (sq_nonneg ((n : ℝ) + 2)) gain_pos.le]
    apply (add_le_add (exp_le_exp.mpr hv) (exp_le_exp.mpr hu)).trans
    rw [← two_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

end
end
end Sudoku.Mesh
