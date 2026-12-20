module

public import Sudoku.DiscEnergy

/-! # Exponential moments for exceptional rows and symbols -/

namespace Sudoku.Network.Disc
@[expose] public section
open Finset Real Mesh Filter
open Masking (series series_quadratic term rows rowScale rowScale_pos lower level)
noncomputable section
variable {m j A T : ℕ} {a K L : ℝ}

def excess (T j : ℕ) := if T < j then j else 0
def charge (K : ℝ) (T : ℕ) (f : ℕ → ℝ) (j : ℕ) := K ^ excess T j * f j

theorem charge_nn (hk : 0 ≤ K) (T : ℕ) {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (j : ℕ) :
    0 ≤ charge K T f j := mul_nonneg (pow_nonneg hk _) (hf _)

theorem row_series (hm : 0 < m) (ha : 0 ≤ a) (hk : 0 ≤ K) (ht : K^4 ≤ T) :
    series (m^2) (charge K T (rows m)) (√m * (√a*1) / rowScale) ≤ exp (2*a) := by
  apply series_quadratic ha (by simp [charge,excess,rows,Letters.rowWeight]) (by simp [charge,rows])
  intro j hj
  by_cases he : T < j
  · have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hjp : 0 < (j:ℝ) := by linarith
    have hq : K ≤ √(√j) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
      rw [Masking.fourth (by positivity)]
      exact ht.trans (Nat.cast_le.mpr he.le)
    have hx : term (charge K T (rows m)) (√m * (√a*1) / rowScale) j =
        term (rows m) (√m * (√a*K) / rowScale) j := by
      simp only [term,charge,excess,ite_eq_left he,mul_one,div_pow,mul_pow]
      ring
    rw [hx]
    apply (Masking.row_term hm hj hk).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb : √(√j) * (√a*K) / j ≤ √a / √j := by
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hq (sqrt_nonneg a)) (sqrt_nonneg _)) hjp.le).trans
      rw [mul_left_comm,mul_self_sqrt (by positivity)]
      field_simp
      rw [sq_sqrt (by positivity)]
    apply (pow_le_pow_left₀ (by positivity) hb j).trans
    by_cases hl : a ≤ 1
    · apply (pow_le_pow_left₀ (by positivity)
        (div_le_self (sqrt_nonneg a) (one_le_sqrt.mpr hj')) j).trans
      have h := pow_le_pow_of_le_one (sqrt_nonneg a) (sqrt_le_one.mpr hl) hj
      rw [sq_sqrt ha] at h
      exact h.trans (le_mul_of_one_le_right ha (one_le_exp ha))
    have h : √a / √j ≤ exp (a/j) := by
      rw [← sqrt_div ha]
      apply le_trans _ (add_one_le_exp _)
      have hn : 0 ≤ a / j := by positivity
      exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (a/j)]⟩
    apply (pow_le_pow_left₀ (by positivity) h j).trans
    rw [← exp_nat_mul,mul_div_cancel₀ _ hjp.ne']
    exact le_mul_of_one_le_left (exp_pos _).le (le_of_not_ge hl)
  simp only [term,charge,excess,ite_eq_right he,pow_zero,one_mul]
  exact (Masking.row_term hm hj zero_le_one).trans
    (mul_le_mul_of_nonneg_left (Masking.row_factor hj ha (Or.inl rfl)) (by positivity))

theorem column_series (hg : 1 ≤ growth m) (ha : 0 ≤ a) (hl : 0 ≤ L)
    (hL : 10^19 * L ≤ growth m) (hs : growth m ^ 9 * √a ≤ 1) :
    series m (charge L 2 (column m)) (√a / 100) ≤ exp (2*a) := by
  apply series_quadratic ha (by norm_num [charge,excess,column]) (by simp [charge,column])
  intro j hj
  rcases eq_or_lt_of_le hj with rfl | hj
  · norm_num [term,charge,excess,column,reserve,Nat.factorial,div_pow,sq_sqrt ha]
    nlinarith [one_le_exp ha]
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hp : 0 < growth m := by linarith
  have he : L * (4 * reserve m j) * (√a / 100) * exp 1 ≤
      j * (1/2 * (growth m ^ 3 * √a)) := by
    have hx : reserve m j ≤ 2 * 10^18 * j * growth m ^ 2 := by
      rw [reserve,ite_eq_right hj.ne']
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hg (n := 2)) (Nat.cast_nonneg (α := ℝ) j),
        mul_le_mul_of_nonneg_right hj' (sq_nonneg (growth m))]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)) hl) (by positivity))
      (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) (exp_pos _).le (by positivity)).trans
    linarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ (j:ℝ) * growth m ^ 2 * √a by positivity),
      show 0 ≤ (j:ℝ) * growth m ^ 3 * √a by positivity]
  rw [term,charge,excess,ite_eq_left hj,column,ite_eq_right (by omega : j ≠ 1),← mul_pow]
  have hr : 0 ≤ reserve m j := by unfold reserve; split <;> positivity
  apply (Masking.scaled_term (by positivity) (by positivity) (by positivity) he).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu : growth m ^ 3 * √a ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (by decide : 3 ≤ 9)) (sqrt_nonneg a)).trans hs
  apply (pow_le_pow_of_le_one (by positivity) hu (show 3 ≤ j by omega)).trans
  rw [show (growth m ^ 3 * √a)^3 = growth m ^ 9 * √a * (√a)^2 by ring,sq_sqrt ha]
  exact (mul_le_of_le_one_left ha hs).trans (le_mul_of_one_le_right ha (one_le_exp ha))

theorem low_scale (hm : 0 < m) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (ha : A < lower m) : growth m ^ 9 * √((A:ℝ) / (m:ℝ)^2) ≤ 1 := by
  have hp : 1 ≤ growth m := by linarith
  have hu : (A:ℝ) ≤ growth m^2 * m := by
    apply (Nat.lt_ceil.mp ha).le.trans
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le_one
  rw [mul_pow,sq_sqrt (by positivity),one_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hu (by positivity)).trans
  rw [← growth_pow m]
  exact le_of_eq (by ring)

def heavy (T : ℕ) (p : Mask m) := ∑ i, excess T (p i).card
def largeSymbols (p : Mask m) := ∑ s, excess 2 (active p s).card
def massBase := NearDisc.cost^2 * exp 1 * exp 4 * rowScale * 100

theorem massBase_nn : 0 ≤ massBase := by
  have := rowScale_pos
  unfold massBase
  positivity

theorem allocated_moment (hm : 0 < m) (hg : 10^16 ≤ growth m) (hlog : log m ≤ growth m / 1000000)
    (hk : 0 ≤ K) (ht : K^4 ≤ T) (hl : 0 ≤ L) (hL : 10^19 * L ≤ growth m) (ha : A < lower m)
    {S : Finset (Mask m)} {D : ℝ} (hS : S ⊆ level m A) (hd : Masking.Allocation S A D) :
    D * (∑ p ∈ S, K ^ heavy T p * L ^ largeSymbols p * majorant p) ≤ massBase ^ A := by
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
  let f := charge K T (rows m)
  let g := charge L 2 (column m)
  have hf := charge_nn hk T (Masking.rows_nn m)
  have hg' := charge_nn hl 2 (column_nn m)
  have he (p) (h : p ∈ S) :
      K ^ heavy T p * L ^ largeSymbols p * majorant p = price m ^ A * Masking.weight f g p := by
    simp only [majorant,Masking.weight,f,g,charge,prod_mul_distrib,prod_pow_eq_pow_sum,
      heavy,largeSymbols,(mem_filter.mp (hS h)).2]
    ring
  have hs : series (m^2) f u ^ m * series m g v ^ (m^2) ≤ exp 4 ^ A := by
    have h₁ := row_series hm (show 0 ≤ (A:ℝ)/m by positivity) hk ht
    rw [mul_one,sqrt_div (by positivity),mul_div_cancel₀ _ (by positivity : √m ≠ 0)] at h₁
    have h₂ := column_series (by linarith : 1 ≤ growth m) (by positivity) hl hL
      (low_scale hm hg hlog ha)
    rw [sqrt_div (by positivity),sqrt_sq (by positivity)] at h₂
    have hn : 0 ≤ series m g v := sum_nonneg fun _ _ ↦ Masking.term_nn hg' hv _
    apply (mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Masking.term_nn hf hu _) h₁ m)
      (pow_le_pow_left₀ hn h₂ (m^2)) (pow_nonneg hn _) (by positivity)).trans
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_pow]
    exact le_of_eq (by field_simp; ring)
  rw [sum_congr rfl he,← mul_sum,mul_left_comm D]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm]
  have hpr : 0 ≤ price m := by unfold price; positivity
  apply (mul_le_mul_of_nonneg_left (Masking.allocation_series hf hg' hu hv hS hd)
    (pow_nonneg hpr A)).trans
  have hfac : (A.factorial : ℝ) ≤ (A:ℝ)^A := by exact_mod_cast Nat.factorial_le_pow A
  apply (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hfac (by positivity))) (pow_nonneg hpr A)).trans
  rw [← mul_pow,← mul_pow,← mul_pow]
  apply le_of_eq
  congr 1
  unfold price massBase u v
  field_simp
  rw [sq_sqrt (by positivity)]

theorem moment (hm : 0 < m) (hg : 10^16 ≤ growth m) (hlog : log m ≤ growth m / 1000000)
    (hk : 0 ≤ K) (ht : K^4 ≤ T) (hl : 0 ≤ L) (hL : 10^19 * L ≤ growth m) (ha : A < lower m) :
    ∑ p ∈ level m A, K ^ heavy T p * L ^ largeSymbols p * majorant p ≤ massBase ^ A := by
  simpa only [one_mul] using allocated_moment hm hg hlog hk ht hl hL ha
    (Subset.refl _) (Masking.level_allocation m A)

theorem moment_eventually (hk : 0 ≤ K) (ht : K^4 ≤ T) (hl : 0 ≤ L) :
    ∀ᶠ m : ℕ in atTop, ∀ A < lower m,
      ∑ p ∈ level m A, K ^ heavy T p * L ^ largeSymbols p * majorant p ≤ massBase ^ A := by
  have h : Tendsto growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  filter_upwards [growth_large,eventually_ge_atTop 1,h.eventually (eventually_ge_atTop (10^19 * L))]
    with m hg hm hL A ha
  exact moment hm hg.1 hg.2 hk ht hl hL ha

def rate := 1 + 2 * massBase
def limit := ⌈(rate ^ 100)^4⌉₊
def exceptional (p : Mask m) : Prop :=
  markCount p ≤ 100 * (heavy limit p + limit * largeSymbols p)

theorem rate_ge : 1 ≤ rate := le_add_of_nonneg_right (by have := massBase_nn; positivity)

theorem limit_pos : 0 < limit := by
  have hr : 0 < rate := zero_lt_one.trans_le rate_ge
  exact Nat.ceil_pos.mpr (by positivity)

theorem mass_eventually : ∀ᶠ m : ℕ in atTop, ∀ A < lower m,
    ∑ p ∈ level m A, majorant p ≤ massBase ^ A := by
  simpa using moment_eventually (T := 1) zero_le_one (by simp) zero_le_one

theorem geometric (h : rate ^ A * a ≤ massBase ^ A) : a ≤ (1/2:ℝ)^A := by
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le rate_ge) A)
  rw [← mul_pow]
  exact h.trans (pow_le_pow_left₀ massBase_nn (by unfold rate; linarith) _)

open scoped Classical in
theorem exceptional_eventually : ∀ᶠ m : ℕ in atTop, ∀ A < lower m,
    ∑ p ∈ level m A with exceptional p, majorant p ≤ (1/2:ℝ)^A := by
  have hr : 0 < rate := zero_lt_one.trans_le rate_ge
  let k := rate ^ 100
  have hk : 0 ≤ k := pow_nonneg hr.le _
  filter_upwards [moment_eventually hk (show k^4 ≤ limit from Nat.le_ceil _)
    (pow_nonneg hk limit)] with m h A ha
  apply geometric
  apply le_trans _ (h A ha)
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset exceptional _)
    (fun p _ _ ↦ mul_nonneg (by positivity) (majorant_nn p)))
  apply sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_right _ (majorant_nn p)
  have he := (mem_filter.mp hp).2
  unfold exceptional at he
  rw [(mem_filter.mp (mem_filter.mp hp).1).2] at he
  simpa only [k,pow_mul,pow_add] using pow_le_pow_right₀ rate_ge he

end
end
end Sudoku.Network.Disc
