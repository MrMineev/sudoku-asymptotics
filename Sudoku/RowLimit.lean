module

public import Sudoku.SymbolSum

/-! # Small-permanent estimate under a fixed fractional row cutoff -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Real Letters Mesh
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

def rebate := 1 / (4096 * 1600000 * unitCost ^ 2 * exp 1)

def limitFactor := max (threshold 80 + 1) ((3 * exp 1 ^ 2 / rebate^2)^2)

def limited (p : Mask m) := ∀ i, limitFactor * (p i).card ≤ (m : ℝ)^2

theorem rebate_pos : 0 < rebate := by
  have := unitCost_pos
  unfold rebate
  positivity

theorem limited_rows (hm : 0 < m) {p : Mask m} (hp : limited p) :
    ∏ i, rowWeight m (p i).card ≤ rebate^markCount p := by
  rw [markCount,← prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ ↦ by unfold rowWeight; positivity)
  intro i _
  have hr := rebate_pos
  apply pow_le_pow_left₀ (sqrt_nonneg _)
  rw [sqrt_le_left hr.le,div_le_iff₀ (by positivity),mul_comm (rebate^2),← div_le_iff₀ (pow_pos hr 2),
    mul_div_right_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans (hp i)

theorem charge_bill (hm : 0 < m) (z : Cell m → ℂ) (I : Finset (Fin m)) :
    ((unitCost / m)^2 * (m * exp 1 * rebate))^I.card * rowBill z I ^ 2 *
      (4 * (200000 * reserve z I.card))^I.card ≤ charge z I := by
  rw [rowBill,← prod_const (s := I),← prod_const (s := I) (b := 4 * _),
    ← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    have := reserve_pos z I.card
    have := rebate_pos
    positivity
  intro i _
  have hu := unitCost_pos
  apply le_trans (b := surcharge z I.card i ^ 2 * reserve z I.card / (8192 * m))
  · unfold rebate
    exact le_of_eq (by field_simp; ring)
  apply (div_le_div_of_nonneg_right (surcharge_cost z I.card i) (by positivity)).trans
  unfold fee
  exact le_of_eq (by ring)

theorem limited_energy (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hp : modulus z ≤ exp (-80)) {p : Mask m} (hl : limited p) :
    outputEnergy (atFrequency z (linearCentre z)) p ≤
      (unitBase z^(m^2))^2 * ∏ s, charge z (active p s) := by
  let d : Fin m := ⟨0,hm⟩
  have hr : rowCost d p ≤ (m * exp 1 * rebate)^markCount p := by
    rw [mul_pow]
    exact (row_cost_explicit d p).trans (mul_le_mul_of_nonneg_left (limited_rows hm hl)
      (by positivity))
  have hn : 0 ≤ premium z p := by
    apply prod_nonneg
    intro s _
    have := reserve_pos z (active p s).card
    positivity
  apply (linear_energy hm hz hp d p).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hn) (sq_nonneg _)).trans
  have hb := prod_le_prod₀ (s := univ) (fun s _ ↦ by
    have := reserve_pos z (active p s).card
    have := rebate_pos
    positivity) (fun s _ ↦ charge_bill hm z (active p s))
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,sum_active,prod_pow,mul_pow (_ ^ 2),
    ← pow_mul (unitCost / m),mul_comm 2,pow_mul]
  unfold billProduct premium
  exact le_of_eq (by ring)

theorem limited_joint (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hp : modulus z ≤ exp (-80)) (hd : deviation z ≤ 512 * decay z + 1)
    {P : Finset (Mask m)} (hP : ∀ p ∈ P, limited p) :
    joint P (atFrequency z (linearCentre z)) ≤ prefactor m * damping z * exp (2 * (m:ℝ)^2) := by
  apply le_of_sq_le_sq _ (by unfold prefactor damping; positivity)
  rw [joint_square]
  apply (sum_le_sum fun p h ↦ limited_energy hm hz hp (hP p h)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ P)
    (fun _ _ _ ↦ prod_nonneg fun _ _ ↦ charge_nn z _)).trans (charge_masks hm z))
    (sq_nonneg _)).trans
  have he : damping z = exp (-2 * (m:ℝ)^2 * decay z) := by
    unfold damping decay
    congr 1
    field_simp
    ring
  rw [he,prefactor,unitBase,mul_pow _ _ (m^2),← exp_nat_mul,← exp_nat_mul,Nat.cast_pow,
    mul_pow,mul_pow,mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul]
  simp only [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  norm_num
  linarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (m:ℝ)),
    mul_nonneg (sq_nonneg (m:ℝ)) (decay_nn z),sq_nonneg (m:ℝ)]

end
end
end Sudoku.Network.Masking
