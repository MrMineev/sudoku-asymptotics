module

public import Sudoku.PinDensity

/-! # Price of the forbidden letters and residuals in a pinned mask -/

namespace Sudoku.Pinning
@[expose] public section
open Network Masking Letters Finset Real
open Compression (volume)
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {c : Centres m} {H I : Finset (Fin m)}
  {r : Fin m → ℝ} {E : ℝ}

def extra (r : Fin m → ℝ) (R : ℝ) (i : Fin m) := 1 + √(r i / R)

def prize (z : Cell m → ℂ) (n : ℕ) (F : Finset (Fin m)) (y : Fin m) :=
  ticket z n y + if y ∈ F then 1 else 0

theorem prize_nn (z : Cell m → ℂ) (n : ℕ) (F : Finset (Fin m)) (y : Fin m) :
    0 ≤ prize z n F y := add_nonneg (ticket_nn z n y) (by split <;> norm_num)

theorem prize_mass (hm : 0 < m) (z : Cell m → ℂ) (a : ℕ) (H : Finset (Fin m))
    (u : Fin m → Fin m) :
    (a:ℝ) + ∑ y, prize z (a+H.card) (H.image u) y ^ 2 ≤
      500000 * reserve z (a+H.card) := by
  have h (y) : prize z (a+H.card) (H.image u) y ^ 2 ≤
      2 * ticket z (a+H.card) y ^ 2 + if y ∈ H.image u then 2 else 0 := by
    unfold prize
    split <;> nlinarith [sq_nonneg (ticket z (a+H.card) y - 1)]
  apply (add_le_add le_rfl (sum_le_sum fun y _ ↦ h y)).trans
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul]
  have ht := ticket_budget hm z (a+H.card)
  rw [Nat.cast_add] at ht
  linarith [Nat.cast_le (α := ℝ) |>.mpr (card_image_le (s := H) (f := u)),
    reserve_pos z (a+H.card),Nat.cast_nonneg (α := ℝ) a]

theorem gain_price (hr : ∀ i y, ‖residual z c i y‖ ≤ √(r i / m)) (hr₀ : ∀ i, 0 ≤ r i)
    (n : ℕ) (F : Finset (Fin m)) (i y : Fin m) :
    gain z c n F i y ≤ extra r (reserve z n) i * prize z n F y := by
  have hp := reserve_pos z n
  have hu := hr i y
  rw [show √(r i / m) = √(r i / reserve z n) * √(reserve z n / m) by
    rw [← sqrt_mul (div_nonneg (hr₀ i) hp.le),div_mul_div_cancel₀ hp.ne']] at hu
  have hv : 0 ≤ Plan.variation (permMatrix z) y / (m : ℝ)^2 := by
    unfold Plan.variation; positivity
  have hw : 0 ≤ letterWeight 1 10 z n y + if y ∈ F then 1 else 0 := by
    unfold letterWeight; split <;> positivity
  have hn := mul_nonneg (sqrt_nonneg (r i / reserve z n)) hw
  unfold gain letterFactor extra prize ticket
  rw [div_pow,div_div_eq_mul_div _ ((m:ℝ)^2),mul_div_right_comm]
  unfold letterWeight at *
  linarith [sqrt_nonneg (reserve z n / m)]

def price (z : Cell m → ℂ) (r : Fin m → ℝ) (b : ℕ) (E : ℝ) (I : Finset (Fin m)) :=
  E * (10 * Plan.constant 11 / m)^I.card * ∏ i ∈ I, extra r (reserve z (I.card+b)) i

theorem forced_price (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hc : ∀ i j, m * ‖c i j‖ ≤ 10) (hd : Disjoint H I)
    (he : MinorBound (m/10) E (permMatrix z) H) (hE : 0 ≤ E)
    (hr : ∀ i y, ‖residual z c i y‖ ≤ √(r i / m)) (hr₀ : ∀ i, 0 ≤ r i)
    (u v : Fin m → Fin m) :
    ‖(force H u (markedMatrix z c I v)).permanent‖ ≤
      price z r H.card E I * soloProduct (prize z (I.card+H.card) (H.image u)) I v := by
  apply (forced_letters hm hz hc hd he hE u v).trans
  rw [price,mul_assoc _ (∏ i ∈ I, _)]
  apply mul_le_mul_of_nonneg_left _ (by unfold Plan.constant; positivity)
  apply (prod_le_prod₀ (fun i _ ↦ (sqrt_nonneg _).trans (floor_gain _ _ _ _ _ _))
    (fun i _ ↦ gain_price hr hr₀ _ _ i (v i))).trans
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (prod_le_prod_of_subset_of_one_le₀
    (filter_subset _ _) (fun _ _ ↦ by unfold extra; positivity)
    (fun _ _ _ ↦ le_add_of_nonneg_right (sqrt_nonneg _)))
    (prod_nonneg fun _ _ ↦ prize_nn _ _ _ _)

def fees (z : Cell m → ℂ) (r q : Fin m → ℝ) (b : ℕ) (n : ℕ) (i : Fin m) :=
  q i * (reserve z (n+b) + r i) / (10^12 * m)

theorem price_charge (hm : 0 < m) (z : Cell m → ℂ) (hr₀ : ∀ i, 0 ≤ r i)
    {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i) (b : ℕ) (E : ℝ) (I : Finset (Fin m)) :
    price z r b E I ^ 2 * ((4 * (500000 * reserve z (I.card+b)))^I.card *
      ∏ i ∈ I, (m * exp 1 * rebate * q i)) ≤ E^2 * ∏ i ∈ I, fees z r q b I.card i := by
  rw [price,mul_pow,mul_pow,mul_assoc (E^2),mul_assoc (E^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [pow_right_comm _ _ 2,← prod_const (s := I),← prod_pow,
    ← prod_const (s := I) (b := 4 * _),← prod_mul_distrib,← prod_mul_distrib,
    ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    have := reserve_pos z (I.card+b)
    have := rebate_pos
    have := hq i
    positivity
  intro i _
  let R := reserve z (I.card+b)
  have hp : 0 < R := reserve_pos _ _
  have hu : extra r R i ^ 2 * R ≤ 2 * (R + r i) := by
    have ht : √(r i/R)^2 * R = r i := by
      rw [sq_sqrt (div_nonneg (hr₀ i) hp.le),div_mul_cancel₀ _ hp.ne']
    unfold extra
    nlinarith [mul_nonneg (sq_nonneg (1-√(r i/R))) hp.le]
  have hlarge : (10:ℝ)^12 ≤ exp 20 ^ 2 := by
    rw [← exp_nat_mul]
    norm_num
    have h : (2:ℝ)^40 ≤ exp 1 ^ 40 := pow_le_pow_left₀ (by norm_num)
      (by linarith [exp_one_gt_d9]) _
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  have hq' := hq i
  have hh := hr₀ i
  apply le_trans (b := extra r R i ^ 2 * R * q i / (2 * exp 20 ^ 2 * m))
  · have hc : 0 < Plan.constant 11 := by unfold Plan.constant; norm_num
    change (10 * Plan.constant 11 / m)^2 * extra r R i ^ 2 *
      (4 * (500000 * R) * (m * exp 1 * rebate * q i)) ≤ _
    unfold rebate unitCost
    field_simp
    nlinarith [sq_nonneg (extra r R i)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hq') (by positivity)).trans
  change _ ≤ q i * (R + r i) / (10^12 * m)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hlarge (mul_nonneg hq' (add_nonneg hp.le hh))]

end
end
end Sudoku.Pinning
