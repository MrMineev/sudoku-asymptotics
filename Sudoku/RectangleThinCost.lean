module

public import Sudoku.RectangleThinFourier
public import Sudoku.RectangleFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The costs of partial balance and the excluded column are subexponential on the cubic scale -/

namespace Sudoku.Rect.ThinStack
@[expose] public section
open Compression Finset Real Filter
open scoped Classical
noncomputable section
variable {m k h : ℕ} {η : ℝ}

theorem balance_price : ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    (multiplicity m k h:ℝ) ≤ U m k h * exp ((90 + 4 * log m) * (m:ℝ)^2) := by
  filter_upwards [Mesh.growth_large,Stack.relative_range,eventually_ge_atTop 4]
    with m hg hr hm k h hh hp hk
  have h0 : 0 < m := by omega
  have hc := comparison_pos m k h
  have he := (hr k h hh hp hk).1
  rw [Rect.relative,le_div_iff₀ (by positivity)] at he
  have hl : Stack.base m ^ (m^2) ≤ comparison m k h := by
    have hn : 0 ≤ Stack.base m := by unfold Stack.base; positivity
    apply (pow_le_pow_of_le_one hn (Stack.base_unit h0)
      (Nat.pow_le_pow_left (Nat.sub_le m 1) 2)).trans
    apply (Stack.base_small hm hg.1 hh (by omega : k < m)).trans
    apply mul_le_of_le_one_right hc.le
    rw [Stack.decay,exp_le_one_iff]
    have : 0 < Mesh.growth m := by linarith [hg.1]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by simp) this.le) (by norm_num)
  have hb := one_le_pow₀ (Stack.base_cost h0) (n := m^2)
  rw [mul_pow,← exp_nat_mul,Nat.cast_pow] at hb
  have hu := hb.trans (mul_le_mul_of_nonneg_right hl (exp_pos _).le)
  rw [U_prob hh.le (by omega),mul_assoc]
  apply le_mul_of_one_le_right (Nat.cast_nonneg _)
  apply le_trans hu
  apply le_trans _ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← mul_assoc (1/2:ℝ),mul_comm (1/2:ℝ),mul_assoc,mul_assoc,← exp_add,
    one_div,inv_mul_eq_div]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [correction_lower hh hk]

theorem normalized (he : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
      ∀ f : Placement m h, ∀ A : Maps m k, (∀ i, Thin γ (A i)) →
      Compression.volume m ^ k * lengthSq (onStack f fun i ↦ tensor (A i)) ≤
        (U m k h:ℝ)^2 * exp (η * (m:ℝ)^3) := by
  obtain ⟨γ,hγ,hb⟩ := joint_permutation (half_pos he)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [balance_price,Mesh.log_small (show 0 < η/40 by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (720/η)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/γ^2))]
    with m hc hl hm hg k h hh hp hk f A ha
  have h0 : 0 < m := by omega
  apply (thin_stack (γ := γ) (η := η/2) (hb h0) hp (by omega)
    ((div_le_iff₀ (by positivity)).mp hg) f ha).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hc k h hh hp hk) 2)
    (by positivity)).trans
  have hx : (m:ℝ)^2 = exp (2 * log m) := by
    rw [two_mul,exp_add,exp_log (by positivity),sq]
  rw [mul_pow,mul_assoc,hx,← exp_add,← exp_nat_mul,← exp_nat_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp]
  push_cast
  have hu : 180 + 10 * log m + η/2*m ≤ η*m := by
    linarith [(div_le_iff₀ he).mp hm]
  rw [← hx]
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (m:ℝ))]

end
end
end Sudoku.Rect.ThinStack
