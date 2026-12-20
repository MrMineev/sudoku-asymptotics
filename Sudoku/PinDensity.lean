module

public import Sudoku.ForcedLetters

/-! # Comparing the density of exposed words to its unconditioned value -/

namespace Sudoku.Pinning
@[expose] public section
open Network Finset Real Compression
open scoped Classical
noncomputable section
variable {m b : ℕ}

theorem factorial_cost (hm : 0 < m) (hb : 2*b ≤ m) :
    (m:ℝ)^b * (m-b).factorial ≤ m.factorial * exp (2 * (b:ℝ)^2 / m) := by
  have h : b ≤ m := by omega
  have hh : 2 * (b:ℝ) ≤ m := by exact_mod_cast hb
  have ht : (m:ℝ) ≤ ((m-b:ℕ):ℝ) * exp (2 * b / m) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _))
    rw [Nat.cast_sub h,mul_add,← mul_div_assoc,mul_one,← sub_le_iff_le_add,
      le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) b)]
  have hd : ((m-b:ℕ):ℝ)^b ≤ m.descFactorial b := by
    exact_mod_cast (Nat.pow_le_pow_left (show m-b ≤ m+1-b by omega) b).trans
      (Nat.pow_sub_le_descFactorial _ _)
  have hf : ((m-b).factorial:ℝ) * m.descFactorial b = m.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial h
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht b)
    (by positivity : 0 ≤ ((m-b).factorial:ℝ))).trans
  rw [mul_pow,← exp_nat_mul,show (b:ℝ)*(2*b/m) = 2*b^2/m by ring,mul_comm,
    ← mul_assoc,← hf]
  gcongr

theorem pin_density (hm : 0 < m) (hb : 2*b ≤ m) :
    volume m ^ b * ((m-b).factorial:ℝ)^(m^2) ≤
      (m.factorial:ℝ)^(m^2) * exp (2 * (b:ℝ)^2 * m) := by
  have hw : volume m ≤ (m:ℝ)^(m^2) := by
    exact_mod_cast (show Fintype.card (X m) ≤ m^(m^2) by
      simpa [Word,Symbol] using Fintype.card_subtype_le (Balanced (m := m)))
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (volume_pos m).le hw b)
    (by positivity : 0 ≤ ((m-b).factorial:ℝ)^(m^2))).trans
  rw [pow_right_comm (m:ℝ),← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) (factorial_cost hm hb) (m^2)).trans_eq
  rw [mul_pow,← exp_nat_mul,Nat.cast_pow]
  congr 2
  field_simp

theorem minor_mass (hm : 0 < m) {H : Finset (Fin m)} (hb : 2*H.card ≤ m) {z : Cell m → ℂ}
    (hz : ∀ e, ‖z e‖ = 1) :
    MinorBound (m/10) ((m-H.card).factorial:ℝ) (permMatrix z) H := by
  intro k hk r c _
  have hs : m-H.card = k := by omega
  have ht : (m:ℝ) ≤ 2*k := by exact_mod_cast (show m ≤ 2*k by omega)
  have hd : (m:ℝ)/10 * exp (9/8) ≤ k := by
    have hh : exp (9/8) ≤ 5 := by
      rw [show (9:ℝ)/8 = 1 + 1/8 by norm_num,exp_add]
      have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/8)
        (by norm_num : (1:ℝ)/8 < 1)
      nlinarith [exp_one_lt_d9,exp_pos 1,exp_pos (1/8)]
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]
  have ha : UnitPhase ((permMatrix z).submatrix r c) := fun i j ↦ hz (c j,r i)
  simpa [hs] using envelope_decay ha (by positivity) hd (t := 0) le_rfl (by norm_num)

end
end
end Sudoku.Pinning
