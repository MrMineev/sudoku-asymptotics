module

public import Sudoku.LetterBound

/-! # Damping for the weighted maximum of all phase minors -/

namespace Sudoku
@[expose] public section
open Real
noncomputable section
variable {n : ℕ} {w t : ℝ}

private theorem depth_bound {A : Square ℂ n} (ha : UnitPhase A)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hs : t * (n : ℝ)^3 ≤ 1/128) :
    ∃ a ≤ n, envelope w A * exp (t * rectEnergy A) ≤
      (n-a).factorial * (w * exp (1/8))^a := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [envelope,rectEnergy,Matrix.permanent_isEmpty]⟩
  | succ n ih =>
    rcases envelope_cases w A with he | ⟨i,j,he⟩
    · exact ⟨0,Nat.zero_le _,by simpa [he] using permanent_damping ha ht hs⟩
    have hu : t * (n : ℝ)^3 ≤ 1/128 :=
      le_trans (mul_le_mul_of_nonneg_left (by gcongr; omega) ht) hs
    obtain ⟨a,ha',hb⟩ := ih (ha.minor i j) hu
    refine ⟨a+1,by omega,?_⟩
    apply (mul_le_mul_of_nonneg_left (Network.minor_penalty ha ht hs i j)
      (envelope_nonneg w A)).trans
    rw [he,Nat.succ_sub_succ_eq_sub,pow_succ,← mul_assoc _ ((w * exp (1/8))^a)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ w * exp (1/8)))
    exact le_of_eq (by ring)

theorem envelope_decay {A : Square ℂ n} (ha : UnitPhase A)
    (hw : 0 ≤ w) (hd : w * exp (9/8) ≤ n)
    (ht : 0 ≤ t) (hs : t * (n : ℝ)^3 ≤ 1/128) :
    envelope w A ≤ n.factorial * exp (-(t * rectEnergy A)) := by
  obtain ⟨a,ha',hb⟩ := depth_bound ha hw ht hs
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  apply hb.trans
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (exp 1)^a)
  rw [mul_assoc,← mul_pow,mul_assoc,← exp_add,show (1:ℝ)/8+1 = 9/8 by norm_num]
  apply le_trans _ (Network.factorial_ratio ha')
  gcongr

end
end
end Sudoku
