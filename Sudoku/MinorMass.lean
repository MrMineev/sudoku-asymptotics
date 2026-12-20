module

public import Sudoku.TotalBound

/-! # Uniform mesh normalization after deleting any number of lines -/

namespace Sudoku.Pinning
@[expose] public section
open Real Mesh Filter
noncomputable section
variable {m k : ℕ} {ε : ℝ}

theorem minor_mass_change (hm : 0 < m) (hk : k ≤ m) :
    mass k ^ (k^2) ≤ mass m ^ (m^2) *
      exp (((m-k:ℕ):ℝ) * m * (1 + 2 * log (3*m))) := by
  let d : ℝ := ((m-k:ℕ):ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have he : d = m - (k:ℝ) := Nat.cast_sub hk
  have hp := mass_pos hm
  have hu : mass k ^ (k^2) ≤ mass m ^ (k^2) * exp (d*m) := by
    by_cases h : k = 0
    · rw [h]
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,pow_zero,one_mul]
      exact one_le_exp_iff.mpr (by positivity)
    have hn := Nat.pos_of_ne_zero h
    have ht : mass k ≤ mass m * exp (d/k) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp.le)
      apply mass_ratio hn hk (by positivity)
      have h₁ : 1 ≤ d/k + 1 := le_add_of_nonneg_left (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_self_pow₀ h₁ (by decide : 2 ≠ 0))
        (Nat.cast_nonneg _))
      rw [add_mul,div_mul_cancel₀ _ (by positivity),he]
      linarith
    apply (pow_le_pow_left₀ (mass_pos hn).le ht _).trans
    rw [mul_pow,← exp_nat_mul,Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp,show (k:ℝ)^2 * (d/k) = d*k by field_simp]
    gcongr
  have hx : 1 ≤ mass m ^ (m^2-k^2) * exp (2*d*m*log (3*m)) := by
    have hy := one_le_pow₀ (mass_lower hm) (n := m^2-k^2)
    rw [mul_comm,mul_pow] at hy
    apply hy.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [← exp_log (by positivity : 0 < 3*(m:ℝ)),← exp_nat_mul,exp_le_exp,
      Nat.cast_sub (by gcongr : k^2 ≤ m^2),Nat.cast_pow,Nat.cast_pow,exp_log (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by linarith))
    rw [he]
    nlinarith [sq_nonneg ((m:ℝ)-k)]
  apply hu.trans
  apply (le_mul_of_one_le_right (by positivity) hx).trans_eq
  rw [show ((m-k:ℕ):ℝ) * m * (1 + 2 * log (3*m)) =
    d*m + 2*d*m*log (3*m) by unfold d; ring,exp_add,
    show mass m ^ (m^2) = mass m ^ (k^2) * mass m ^ (m^2-k^2) by
      rw [← pow_add,Nat.add_sub_of_le (by gcongr)]]
  ring

theorem minor_mass_small (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≤ m, mass k ^ (k^2) ≤
      mass m ^ (m^2) * exp (ε * ((m-k:ℕ):ℝ) * (m:ℝ)^2) := by
  filter_upwards [eventually_ge_atTop 1,log_small (show 0 < ε/4 by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2+4*log 3)/ε))]
    with m hm hl ht k hk
  have hp := mass_pos hm
  apply (minor_mass_change hm hk).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,log_mul (by norm_num) (by positivity)]
  rw [div_le_iff₀ hε] at ht
  linarith [mul_le_mul_of_nonneg_left (show 1 + 2 * (log 3 + log m) ≤ ε * m by linarith)
    (by positivity : 0 ≤ ((m-k:ℕ):ℝ)*m)]

end
end
end Sudoku.Pinning
