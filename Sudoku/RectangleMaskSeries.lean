module

public import Sudoku.RectangleMajorant
public import Sudoku.DiscSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential moments of all nonpairs, including singleton symbols -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Real Filter
open Mesh (growth growth_pow)
open Network.Disc (charge excess heavy)
open Network.Masking (series term rowScale rowScale_pos level)
open scoped Classical
noncomputable section
variable {m A T : ℕ} {K L : ℝ}

def nonpair (j : ℕ) := if j = 2 then 0 else j
def nonpairs (q : Mask m) := ∑ s, nonpair (Network.active q s).card
def tilted (m : ℕ) (L : ℝ) (j : ℕ) := L^nonpair j * symbolCost m j

theorem tilted_nn (m : ℕ) (hl : 0 ≤ L) (j : ℕ) : 0 ≤ tilted m L j :=
  mul_nonneg (pow_nonneg hl _) (symbolCost_nn ..)

theorem tilted_sum (hm : 0 < m) (L v : ℝ) :
    series m (tilted m L) v =
      series m (charge L 2 (Network.Disc.column m)) v + L * (12/m) * v := by
  have he (j : ℕ) : term (tilted m L) v j =
      term (charge L 2 (Network.Disc.column m)) v j +
        if j = 1 then L * (12/m) * v else 0 := by
    by_cases h : j = 1
    · simp [h,term,tilted,nonpair,symbolCost,charge,Network.Disc.column]
    have hu : nonpair j = excess 2 j := by unfold nonpair excess; split_ifs <;> omega
    simp only [term,tilted,charge,symbolCost,hu,ite_eq_right h,add_zero]
  simp only [series,he,sum_add_distrib,sum_ite_eq',mem_range,
    ite_eq_left (show 1 < m+1 by omega)]

theorem small_scale (hm : 0 < m) (ha : A ≤ smallLimit m) :
    growth m ^ 9 * √((A:ℝ) / (m:ℝ)^2) ≤ 1 := by
  have hu : (A:ℝ) ≤ growth m^2 * m := by
    apply ((Nat.cast_le.mpr ha).trans (Nat.floor_le (by positivity : 0 ≤ (m:ℝ)^(1.02:ℝ)))).trans
    rw [growth,← rpow_mul_natCast (by positivity)]
    have hn : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [show (m:ℝ) ^ ((20:ℝ)⁻¹ * ↑(2:ℕ)) * m = (m:ℝ)^((20:ℝ)⁻¹ * ↑(2:ℕ) + 1)
      by rw [rpow_add (by positivity),rpow_one]]
    exact rpow_le_rpow_of_exponent_le hn (by norm_num)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le_one
  rw [mul_pow,sq_sqrt (by positivity),one_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  rw [← growth_pow m]
  exact le_of_eq (by ring)

theorem tilted_series (hm : 0 < m) (hg : 1 ≤ growth m) (hl : 0 ≤ L)
    (hL : 10^19 * L ≤ growth m) (ha : A ≤ smallLimit m) :
    series m (tilted m L) (√A / m / 100) ≤
      exp (2 * ((A:ℝ) / (m:ℝ)^2) + L * (12/m) * (√A / m / 100)) := by
  have ht := Network.Disc.column_series hg (by positivity) hl hL (small_scale hm ha)
  rw [sqrt_div (by positivity),sqrt_sq (by positivity)] at ht
  rw [tilted_sum hm,exp_add]
  apply (add_le_add ht le_rfl).trans
  have he {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : exp x + y ≤ exp x * exp y := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp y) (exp_pos x).le)
    rw [mul_add,mul_one,add_comm]
    exact add_le_add (le_mul_of_one_le_left hy (one_le_exp hx)) le_rfl
  exact he (by positivity) (by positivity)

def momentBase := scaleCost^2 * exp 1 * exp 5 * rowScale * 100

theorem momentBase_nn : 0 ≤ momentBase := by
  have := rowScale_pos
  unfold momentBase
  positivity

theorem joint_series (hm : 0 < m) (hg : 1 ≤ growth m) (hk : 0 ≤ K) (ht : K^4 ≤ T)
    (hl : 0 ≤ L) (hL : 10^19 * L ≤ growth m) (ha : A ≤ smallLimit m) :
    series (m^2) (charge K T (Masking.rows m)) (√A / rowScale) ^ m *
      series m (tilted m L) (√A / m / 100) ^ (m^2) ≤ exp (L^2) * exp 5 ^ A := by
  have h₁ := Network.Disc.row_series hm (show 0 ≤ (A:ℝ)/m by positivity) hk ht
  rw [mul_one,sqrt_div (by positivity),mul_div_cancel₀ _ (by positivity : √m ≠ 0)] at h₁
  have h₂ := tilted_series hm hg hl hL ha
  have hn : 0 ≤ series m (tilted m L) (√A / m / 100) :=
    sum_nonneg fun _ _ ↦ Masking.term_nn (tilted_nn m hl) (by positivity) _
  have hr := rowScale_pos
  have hf := Network.Disc.charge_nn hk T (Masking.rows_nn m)
  apply (mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Masking.term_nn hf
    (by positivity) _) h₁ m) (pow_le_pow_left₀ hn h₂ (m^2)) (pow_nonneg hn _) (by positivity)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp,Nat.cast_pow]
  have he : (m:ℝ) * (2 * (A / m : ℝ)) + (m:ℝ)^2 *
      (2 * ((A:ℝ) / (m:ℝ)^2) + L * (12/m) * (√A / m / 100)) =
      4*A + 12/100 * L * √A := by field_simp; ring
  rw [he]
  nlinarith [sq_nonneg (L - √A),sq_sqrt (Nat.cast_nonneg A),sq_nonneg L,
    mul_nonneg hl (sqrt_nonneg (A:ℝ))]

theorem mask_moment (hm : 0 < m) (hg : 1 ≤ growth m) (hk : 0 ≤ K) (ht : K^4 ≤ T)
    (hl : 0 ≤ L) (hL : 10^19 * L ≤ growth m) (ha : A ≤ smallLimit m)
    {S : Finset (Mask m)} {D : ℝ} (hS : S ⊆ level m A) (hd : Masking.Allocation S A D) :
    D * (∑ p ∈ S, K ^ heavy T p * L ^ nonpairs p * allMajorant p) ≤
      exp (L^2) * momentBase ^ A := by
  let u := √A / rowScale
  let v := √A / m / 100
  have hr := rowScale_pos
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hp : 0 < (u*v)^A := by
    by_cases h : A = 0
    · rw [h,pow_zero]; norm_num
    have : 0 < A := Nat.pos_of_ne_zero h
    unfold u v
    positivity
  let f := charge K T (Masking.rows m)
  let g := tilted m L
  have hf := Network.Disc.charge_nn hk T (Masking.rows_nn m)
  have he (p) (h : p ∈ S) :
      K ^ heavy T p * L ^ nonpairs p * allMajorant p =
        slotPrice m ^ A * Masking.weight f g p := by
    simp only [allMajorant,Masking.weight,f,g,charge,tilted,prod_mul_distrib,prod_pow_eq_pow_sum,
      heavy,nonpairs,(mem_filter.mp (hS h)).2]
    ring
  rw [sum_congr rfl he,← mul_sum,mul_left_comm D]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm]
  have hpr : 0 ≤ slotPrice m := by unfold slotPrice; positivity
  apply (mul_le_mul_of_nonneg_left (Masking.allocation_series hf (tilted_nn m hl) hu hv hS hd)
    (pow_nonneg hpr A)).trans
  have hfac : (A.factorial : ℝ) ≤ (A:ℝ)^A := by exact_mod_cast Nat.factorial_le_pow A
  apply (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (joint_series hm hg hk ht hl hL ha)
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hfac (by positivity)))
    (pow_nonneg hpr A)).trans
  rw [mul_left_comm ((A:ℝ)^A),mul_left_comm (slotPrice m ^ A),mul_left_comm ((u*v)^A),
    ← mul_pow,← mul_pow,← mul_pow]
  apply le_of_eq
  congr 2
  unfold slotPrice momentBase u v
  field_simp
  rw [sq_sqrt (by positivity)]

end
end
end Sudoku.Rect.Stack
