module

public import Sudoku.MeshRecursion
public import Sudoku.Cutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cost of restoring the Poisson scale after two deletions -/

namespace Sudoku.Mesh
@[expose] public section
open Real Filter
noncomputable section

def gain := (tolerance / 4) ^ 2 / 8

theorem gain_pos : 0 < gain := by unfold gain tolerance; positivity

private theorem mass_change {n m : ℕ} (hn : 0 < n) (he : m = n + 2) :
    mass n ^ (n^2) ≤ mass m ^ (m^2) * exp (2 * m + 4 * m * log (3*m)) := by
  have hm : 0 < m := by omega
  have he' : (m : ℝ) = n + 2 := by exact_mod_cast he
  have ht : mass n ≤ mass m * exp (2/n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (mass_pos hm).le)
    apply mass_ratio hn (by omega) (by positivity)
    have h : 1 ≤ (2 : ℝ)/n + 1 := le_add_of_nonneg_left (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_self_pow₀ h (by decide : 2 ≠ 0))
      (Nat.cast_nonneg _))
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]; linarith
  have hp := mass_pos hm
  have hu : mass n ^ (n^2) ≤ mass m ^ (n^2) * exp (2*m) := by
    apply (pow_le_pow_left₀ (mass_pos hn).le ht _).trans
    rw [mul_pow, ← exp_nat_mul, Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp, show (n : ℝ)^2 * (2/n) = 2*n by field_simp]; linarith
  have hx : 1 ≤ mass m ^ (m^2-n^2) * exp (4*m*log (3*m)) := by
    have heq : exp (4*m*log (3*m)) = (3*(m : ℝ))^(4*m) := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 4), ← Nat.cast_mul, exp_nat_mul, exp_log (by positivity)]
    rw [heq]
    have hy := one_le_pow₀ (mass_lower hm) (n := m^2-n^2)
    rw [mul_comm, mul_pow] at hy
    apply hy.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact pow_le_pow_right₀ (by linarith) (by rw [Nat.sub_le_iff_le_add]; subst m; nlinarith)
  apply hu.trans
  apply (le_mul_of_one_le_right (by positivity) hx).trans_eq
  rw [exp_add, show mass m ^ (m^2) = mass m ^ (n^2) * mass m ^ (m^2-n^2) by
    rw [← pow_add, Nat.add_sub_of_le (by gcongr; omega)]]
  ring

theorem log_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, log m ≤ a * m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (isLittleO_log_id_atTop.bound ha)]
    with m h
  simpa using (le_abs_self (log m)).trans (by simpa using h : |log m| ≤ a * (m : ℝ))

theorem deletion_cost : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m = n+2 →
    (m : ℝ)^4 * exp (-(m : ℝ)^2 * gain) * mass n ^ (n^2) ≤
      mass m ^ (m^2) * exp (-(m : ℝ)^2 * gain / 2) := by
  have ht : Tendsto (fun m : ℕ ↦ (m : ℝ) * gain) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const gain_pos
  filter_upwards [eventually_ge_atTop 3, log_small (show 0 < gain / 16 by
    have := gain_pos; positivity), ht.eventually (eventually_ge_atTop 100)] with m hm hl hg n he
  have hn : 0 < n := by omega
  have hm' : 0 < m := by omega
  apply (mul_le_mul_of_nonneg_left (mass_change hn he) (by positivity :
    0 ≤ (m : ℝ)^4 * exp (-(m : ℝ)^2 * gain))).trans
  rw [show (m : ℝ)^4 = exp (4 * log m) by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 4), exp_nat_mul, exp_log (by positivity)]]
  rw [← exp_add, mul_left_comm, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (mass_pos hm').le _)
  rw [exp_le_exp, log_mul (by norm_num) (by positivity)]
  change 100 ≤ (m : ℝ) * gain at hg
  linarith [log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3))
      (Nat.cast_nonneg (α := ℝ) m), mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) m)]

end
end
end Sudoku.Mesh
