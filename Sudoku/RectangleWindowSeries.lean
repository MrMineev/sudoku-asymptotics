module

public import Sudoku.RectangleTiltedPins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Allocation series for the intermediate window on a bounded-deviation gauge -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Filter Network Network.Masking
open scoped Classical
noncomputable section
variable {m k A : ℕ}

def flatBudget (j : ℕ) : ℝ := 10^20 * (j+1:ℝ)
def flatColumn (m j : ℕ) := Stack.rebate m j ^ 2 * (4 * flatBudget j)^j
def flatWeight (q : Mask m) := slotPrice m ^ markCount q *
  Masking.weight (Masking.rows m) (flatColumn m) q

theorem flat_nn (m j : ℕ) : 0 ≤ flatColumn m j := by
  unfold flatColumn flatBudget; positivity

theorem flat_series (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    series m (flatColumn m) (a / 10^23) ≤ exp (2*a^2 + a/m) := by
  let g := fun j ↦ if j = 1 then 0 else flatColumn m j
  have hg : series m g (a / 10^23) ≤ exp (2*a^2) := by
    apply series_quadratic (sq_nonneg _) (by simp [g,flatColumn,Stack.rebate]) (by simp [g])
    intro j hj
    have hn : j ≠ 1 := by omega
    simp only [term,g,flatColumn,Stack.rebate,ite_eq_right hn,one_pow,one_mul]
    apply (scaled_term (y := 1/2*a) (by unfold flatBudget; positivity)
      (by positivity) (by positivity) (by
        have h : (2:ℝ) ≤ j := by exact_mod_cast hj
        unfold flatBudget
        apply (mul_le_mul_of_nonneg_left exp_one_lt_d9.le (by positivity)).trans
        linarith [mul_le_mul_of_nonneg_right h ha])).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one ha hu hj).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (sq_nonneg _)))) (by positivity)
  have he (j) : term (flatColumn m) (a / 10^23) j =
      term g (a / 10^23) j + if j = 1 then 8*10^20/m * (a / 10^23) else 0 := by
    by_cases h : j = 1
    · simp [h,term,g,flatColumn,Stack.rebate,flatBudget,sq_sqrt (Nat.cast_nonneg m)]
      left; ring
    simp [g,term,h]
  unfold series at *
  simp only [he,sum_add_distrib,sum_ite_eq',mem_range,ite_eq_left (show 1 < m+1 by omega)]
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  have ht : 8*10^20/m * (a / 10^23) ≤ a/m := by field_simp; linarith
  linarith [mul_le_mul_of_nonneg_right (one_le_exp (by positivity : 0 ≤ 2*a^2))
    (by positivity : 0 ≤ a/m)]

theorem flat_joint (hm : 0 < m) (ha : 0 < A) (hu : A ≤ m^2) :
    series (m^2) (Masking.rows m) (√A * boost m A / rowScale) ^ m *
      series m (flatColumn m) (√A / m / 10^23) ^ (m^2) ≤ exp 5 ^ A := by
  have hr := Masking.row_series (b := boost m A) hm (show 0 ≤ (A:ℝ)/m by positivity) (Or.inr rfl)
  rw [sqrt_div (by positivity),← mul_assoc,mul_div_cancel₀ _ (by positivity : √m ≠ 0)] at hr
  have ht := flat_series hm (a := √A / m) (by positivity) (by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hu⟩)
  have := boost_pos hm ha
  have := rowScale_pos
  apply (mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦
    term_nn (rows_nn m) (by positivity) _) hr m)
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ term_nn (flat_nn m) (by positivity) _) ht (m^2))
    (pow_nonneg (sum_nonneg fun _ _ ↦ term_nn (flat_nn m) (by positivity) _) _)
    (by positivity)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_pow]
  have he : (m:ℝ) * (2 * (A/m:ℝ)) + (m:ℝ)^2 * (2*(√A/m)^2 + √A/m/m) =
      4*A + √A := by field_simp; nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) A)]
  rw [he]
  have h : (1:ℝ) ≤ A := by exact_mod_cast ha
  linarith [show √A ≤ (A:ℝ) by rw [sqrt_le_iff]; constructor <;> nlinarith]

def flatRate := scaleCost^2 * exp 1 * exp 5 * rowScale * 10^23

theorem flat_level (hm : 0 < m) (ha : 0 < A) (hu : A ≤ m^2) :
    ∑ q ∈ level m A, flatWeight q ≤ (flatRate / boost m A)^A := by
  let u := √A * boost m A / rowScale
  let v := √A / m / 10^23
  have hr := rowScale_pos
  have hb := boost_pos hm ha
  have hu' : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hpr : 0 ≤ slotPrice m := by unfold slotPrice; positivity
  have he (q) (h : q ∈ level m A) : flatWeight q =
      slotPrice m ^ A * Masking.weight (Masking.rows m) (flatColumn m) q := by
    rw [flatWeight,(mem_filter.mp h).2]
  rw [sum_congr rfl he,← mul_sum]
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos hu' hv) A)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (series_bound (rows_nn m) (flat_nn m)
    hu'.le hv.le m A) (pow_nonneg hpr _)).trans
  have hf : (A.factorial:ℝ) ≤ (A:ℝ)^A := by exact_mod_cast Nat.factorial_le_pow A
  apply (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (flat_joint hm ha hu)
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hf (by positivity)))
    (pow_nonneg hpr A)).trans
  rw [← mul_pow,← mul_pow,← mul_pow]
  apply le_of_eq
  congr 1
  unfold slotPrice flatRate u v
  field_simp
  rw [sq_sqrt (by positivity)]

theorem window_boost : ∀ᶠ m : ℕ in atTop, ∀ A, smallLimit m < A →
    flatRate / boost m A ≤ exp (-3) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.02)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop ((flatRate * exp 3)^4)),
    eventually_ge_atTop 1] with m ht hm A ha
  have hp := boost_pos hm (Nat.zero_lt_of_lt ha)
  rw [exp_neg,← one_div,div_le_div_iff₀ hp (exp_pos _),one_mul]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hp.le
  rw [boost,fourth (by positivity)]
  apply ht.trans
  have hx : (m:ℝ) ^ (1.02:ℝ) < A :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast ha)
  change (m:ℝ) ^ (0.02:ℝ) ≤ _
  rw [le_div_iff₀ (by positivity),← rpow_add_one (by positivity : (m:ℝ) ≠ 0),
    show (0.02:ℝ)+1=1.02 by norm_num]
  exact hx.le

theorem window_sum : ∀ᶠ m : ℕ in atTop, ∀ k (hk : k ≤ m),
    ∑ p ∈ window m k, flatWeight (pad hk p) ≤ exp (-(smallLimit m:ℝ))^2 := by
  filter_upwards [window_boost,eventually_ge_atTop 5] with m hb hm k hk
  have hm' : 0 < m := by omega
  have hs : m ≤ smallLimit m := Nat.le_floor (by
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ m by exact_mod_cast hm')
      (by norm_num : (1:ℝ) ≤ 1.02))
  let S := (window m k).image (pad hk)
  have ha (q) (h : q ∈ S) : smallLimit m < markCount q ∧ markCount q ≤ m^2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [pad_total]
    exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have ht (q) (h : q ∈ S) : markCount q ∈ range (m^2+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (ha q h).2)
  rw [← sum_image (pad_injective hk).injOn,← sum_fiberwise_of_maps_to ht]
  apply le_trans (b := ∑ _a ∈ range (m^2+1), exp (-3 * smallLimit m))
  · apply sum_le_sum
    intro a _
    let T := S.filter fun p ↦ markCount p = a
    change ∑ q ∈ T, flatWeight q ≤ _
    rcases T.eq_empty_or_nonempty with h|⟨q,hq⟩
    · rw [h,sum_empty]; exact (exp_pos _).le
    obtain ⟨h,he⟩ := mem_filter.mp hq
    obtain ⟨hl,hu⟩ := ha q h
    rw [he] at hl hu
    have hsub : T ⊆ level m a := fun p hp ↦
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦
      show 0 ≤ flatWeight p from mul_nonneg (by unfold slotPrice; positivity)
        (mul_nonneg (prod_nonneg fun _ _ ↦ rows_nn _ _)
          (prod_nonneg fun _ _ ↦ flat_nn _ _)))).trans
    apply (flat_level hm' (Nat.zero_lt_of_lt hl) hu).trans
    have := rowScale_pos
    apply (pow_le_pow_left₀ (by unfold flatRate boost; positivity) (hb a hl) a).trans
    rw [← exp_nat_mul,exp_le_exp]
    linarith [Nat.cast_le (α := ℝ) |>.mpr hl.le]
  rw [sum_const,card_range,nsmul_eq_mul]
  have h : ((m^2+1:ℕ):ℝ) ≤ exp (smallLimit m) := by
    have hx := exp_nat_mul (1:ℝ) m
    rw [mul_one] at hx
    apply le_trans _ (exp_le_exp.mpr (Nat.cast_le.mpr hs))
    rw [hx]
    have he : m^2+1 ≤ 2^m := by
      clear * - hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ 2 m]; nlinarith
    exact (Nat.cast_le.mpr he).trans (by
      push_cast; exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [← exp_add,sq,← exp_add,exp_le_exp]
  linarith

end
end
end Sudoku.Rect.Stack
