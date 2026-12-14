module

public import Sudoku.Scalar
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalizing the mesh sums by the Poisson probability at the mean -/

namespace Sudoku.Mesh
@[expose] public section
open Real Stirling
noncomputable section
variable {n m q : ℕ} {ζ : ℂ}

def mass (n : ℕ) : ℝ := (n / exp 1) ^ n / n.factorial

theorem mass_pos (hn : 0 < n) : 0 < mass n := by unfold mass; positivity

theorem mass_scale (hn : 0 < n) : mass n * √(2*n) * stirlingSeq n = 1 := by
  unfold mass stirlingSeq
  field_simp

theorem mass_le (hn : 0 < n) (hnm : n ≤ m) : mass n * √n ≤ mass m * √m := by
  have ht : stirlingSeq m ≤ stirlingSeq n := by
    cases n <;> cases m <;> try omega
    exact stirlingSeq'_antitone (Nat.le_of_succ_le_succ hnm)
  have hp : 0 < stirlingSeq m := by
    have := hn.trans_le hnm
    unfold stirlingSeq; positivity
  apply le_of_mul_le_mul_right _ hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √2)
  have h₁ := mass_scale hn
  have h₂ := mass_scale (hn.trans_le hnm)
  rw [sqrt_mul (by norm_num)] at h₁ h₂
  nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left ht
    (show 0 ≤ mass n * (√2 * √n) by have := mass_pos hn; positivity)]

theorem mass_lower (hn : 0 < n) : 1 ≤ 3 * n * mass n := by
  have h := mass_le (by decide : 0 < 1) hn
  simp [mass] at h
  rw [← one_div] at h
  change 1 / exp 1 ≤ mass n * √n at h
  have hs : √n ≤ (n : ℝ) := by
    rw [sqrt_le_left (by positivity)]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have he : 1 / (3 : ℝ) ≤ 1 / exp 1 :=
    one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_d9])
  linarith [mul_le_mul_of_nonneg_left hs (mass_pos hn).le]

theorem stirling_gap (hn : 0 < n) (hnm : n ≤ m) :
    log (stirlingSeq n) - log (stirlingSeq m) ≤ 1 / (12*n) - 1 / (12*m) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have hm := hn.trans_le h
    rw [Nat.cast_succ]
    have hs : (1 : ℝ) / (12*m*((m : ℝ)+1)) = 1 / (12*m) - 1 / (12*((m : ℝ)+1)) := by
      field_simp; ring
    linarith [log_stirlingSeq_sdiff_le m]

theorem middle_identity (hn : 0 < n) : middle n * mass (2*n) = mass n ^ 2 := by
  have h : ((2*n).choose n : ℝ) * n.factorial * n.factorial = (2*n).factorial := by
    exact_mod_cast (by rw [two_mul]; exact Nat.add_choose_mul_factorial_mul_factorial n n :
      (2*n).choose n * n.factorial * n.factorial = (2*n).factorial)
  unfold middle mass
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, pow_mul, mul_pow, mul_pow,
    show (2 : ℝ)^2 = 4 by norm_num, ← pow_mul, pow_mul' _ 2 n]
  field_simp
  linear_combination h

theorem middle_bound (hn : 0 < n) : middle n ≤ √2 * mass n := by
  have h := mass_le hn (show n ≤ 2*n by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, sqrt_mul (by norm_num), ← mul_assoc] at h
  have ht := le_of_mul_le_mul_right h (by positivity)
  apply le_of_mul_le_mul_right _ (mass_pos (show 0 < 2*n by omega))
  rw [middle_identity hn, sq]
  exact (mul_le_mul_of_nonneg_left ht (mass_pos hn).le).trans_eq (by ring)

theorem middle_twice (hn : 0 < n) : middle (2*n) ≤ exp (1 / (12*n)) * mass n := by
  have h₂ : 0 < 2*n := by omega
  have hs : stirlingSeq n ≤ exp (1 / (12*n)) * stirlingSeq (2*n) := by
    rw [← log_le_log_iff (by unfold stirlingSeq; positivity)
      (by unfold stirlingSeq; positivity), log_mul (by positivity) (by unfold stirlingSeq; positivity),
      log_exp]
    linarith [stirling_gap hn (show n ≤ 2*n by omega),
      show (0 : ℝ) ≤ 1 / (12 * ↑(2*n)) by positivity]
  apply (middle_bound h₂).trans
  apply le_of_mul_le_mul_right _ (show 0 < √(2*n) * stirlingSeq (2*n) by
    unfold stirlingSeq; positivity)
  have he := mass_scale h₂
  rw [Nat.cast_mul, Nat.cast_ofNat, sqrt_mul (by norm_num)] at he
  calc
    _ = 1 := by rw [← he]; ring
    _ = mass n * √(2*n) * stirlingSeq n := (mass_scale hn).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs
      (by have := mass_pos hn; positivity : 0 ≤ mass n * √(2*n))).trans_eq (by ring)

theorem scalar_mass [NeZero q] (hz : IsPrimitiveRoot ζ q) (hn : 0 < n) (hq : 4*n < q)
    {r : ℝ} (hr : (n : ℝ) ≤ r) :
    scalar ζ q r ≤ q * (mass n * exp (401 / n)) := by
  apply (scalar_bound hz hn hq hr).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp := mass_pos hn
  have hm : middle n + 16 / n ≤ 50 * mass n := by
    have h₁ : (16 : ℝ) / n ≤ 48 * mass n := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mass_lower hn]
    have h₂ : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
    linarith [middle_bound hn, mul_le_mul_of_nonneg_right h₂ hp.le]
  apply (add_le_add (middle_twice hn) (mul_le_mul_of_nonneg_left hm (by positivity))).trans
  have ht : exp (1 / (12*n)) + 400 / n ≤ exp (401 / n) := by
    calc
      _ ≤ exp (1 / n) * (400 / n + 1) := by
        have he : exp (1 / (12*n)) ≤ exp (1 / n) := by rw [exp_le_exp]; field_simp; linarith
        have ht : 1 ≤ exp (1 / n) := one_le_exp_iff.mpr (by positivity)
        linarith [mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 400 / n)]
      _ ≤ _ := by
        rw [show (401 : ℝ)/n = 1/n + 400/n by ring, exp_add]
        exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht hp.le)

end
end
end Sudoku.Mesh
