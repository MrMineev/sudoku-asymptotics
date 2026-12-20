module

public import Sudoku.PhaseCentres

/-! # The two-copy estimate with a separate price for each row error -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Real Letters Mesh
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

def decay (z : Cell m → ℂ) := rectEnergy (permMatrix z) / (512 * (m : ℝ)^3)
def unitCost := exp 20 * (10 * Plan.constant 11)
def unitBase (z : Cell m → ℂ) := m.factorial * exp (-20 - 3 * decay z)
def rowBill (z : Cell m → ℂ) (I : Finset (Fin m)) := ∏ i ∈ I, surcharge z I.card i
def billProduct (z : Cell m → ℂ) (p : Mask m) :=
  unitBase z ^ (m^2) * (unitCost / m)^markCount p * ∏ s, rowBill z (active p s)

theorem decay_nn (z : Cell m → ℂ) : 0 ≤ decay z :=
  div_nonneg (rectEnergy_nonneg _) (by positivity)

theorem unitCost_pos : 0 < unitCost := by unfold unitCost Plan.constant; positivity

theorem unitBase_pos (z : Cell m → ℂ) : 0 < unitBase z := by unfold unitBase; positivity

theorem linear_mark (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hp : modulus z ≤ exp (-80)) (I : Finset (Fin m)) (v : Fin m → Fin m) :
    ‖(markedMatrix z (linearCentre z) I v).permanent‖ ≤
      unitBase z * (unitCost / m)^I.card * rowBill z I * soloProduct (ticket z I.card) I v := by
  have hc (i y) : m * ‖linearCentre z i y‖ ≤ 10 := by
    rw [linearCentre,norm_div,hz,Complex.norm_natCast,mul_div_cancel₀ _ (by positivity)]
    norm_num
  have hH : exp (9/8) ≤ 10 := by
    apply (exp_le_exp.mpr (by norm_num : (9 : ℝ)/8 ≤ 1+1)).trans
    rw [exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  have ht : 1/(128 * (m : ℝ)^3) * (m : ℝ)^3 ≤ 1/128 := by field_simp; exact le_rfl
  have hb := phase_letters hm hz hH hc (by positivity) ht I v
  rw [show 1/(128 * (m : ℝ)^3) * rectEnergy (permMatrix z) = 4 * decay z by
    unfold decay; ring,show (1:ℝ)+10 = 11 by norm_num] at hb
  have hn := decay_nn z
  rcases I.eq_empty_or_nonempty with rfl|hi
  · simp only [marked_empty,card_empty,pow_zero,mul_one,solos,filter_empty,prod_empty,
      rowBill,soloProduct,unitBase] at hb ⊢
    by_cases hd : 20 ≤ decay z
    · exact hb.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity))
    rw [modulus,div_le_iff₀ (by positivity),mul_comm] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity))
  have hs : ∏ i ∈ solos I v, letterFactor 10 z (linearCentre z) I.card i (v i) ≤
      rowBill z I * soloProduct (ticket z I.card) I v := by
    have hf (j) : 0 ≤ letterFactor 10 z (linearCentre z) I.card j (v j) := by
      unfold letterFactor Plan.variation; positivity
    apply (prod_le_prod₀ (fun j _ ↦ hf j) fun j _ ↦ ticket_factor hm hz I.card j (v j)).trans
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (prod_le_prod_of_subset_of_one_le₀
      (filter_subset _ _) (fun _ _ ↦ by unfold surcharge; positivity)
      (fun _ _ _ ↦ le_add_of_nonneg_right (sqrt_nonneg _))) (solo_nonneg (ticket_nn z _) I v)
  apply hb.trans
  rw [mul_assoc _ (rowBill z I)]
  have hC : 0 ≤ Plan.constant 11 := by unfold Plan.constant; positivity
  have hu := unitCost_pos
  have hv := unitBase_pos z
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun j _ ↦
    (by unfold letterFactor Plan.variation; positivity : 0 ≤ letterFactor 10 z
      (linearCentre z) I.card j (v j))) |>.trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [unitBase,unitCost,mul_div_assoc (exp 20),mul_pow (exp 20),← mul_assoc,
    ← exp_nat_mul,mul_assoc _ _ (exp _),← exp_add]
  have hI : (1 : ℝ) ≤ I.card := by exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr hi)
  gcongr _ * exp ?_ * _
  linarith

def prizes (z : Cell m → ℂ) (p : Mask m) := fun s ↦ ticket z (active p s).card

theorem linear_product (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hp : modulus z ≤ exp (-80)) (d : Fin m) (p : Mask m) (x : Labels m) :
    ‖symbolProduct z (linearCentre z) p x‖ ≤
      billProduct z p * factors p (prizes z p) (restrict d p x) := by
  rw [symbolProduct,norm_prod]
  apply (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦
    linear_mark hm hz hp (active p s) (requests x s)).trans
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,prod_pow_eq_pow_sum,sum_active]
  apply le_of_eq
  unfold billProduct
  congr 1
  apply prod_congr rfl
  intro s _
  apply solo_local
  intro i hi
  simp [Letters.restrict,trim,requests,(mem_filter.mp hi).2]

def premium (z : Cell m → ℂ) (p : Mask m) :=
  ∏ s, (4 * (200000 * reserve z (active p s).card))^(active p s).card

theorem linear_energy (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hp : modulus z ≤ exp (-80)) (d : Fin m) (p : Mask m) :
    outputEnergy (atFrequency z (linearCentre z)) p ≤
      billProduct z p ^ 2 * (premium z p * rowCost d p) := by
  have hg := two_copies (f := prizes z p) (B := fun s ↦ 200000 * reserve z (active p s).card)
    (fun s ↦ ticket_nn z _) (fun i ↦ grouped_nn d (p i)) (grouped_pinned d p)
    (fun _ ↦ ticket_budget hm z _)
  rw [← grouped_sum d p (fun u v ↦ factors p (prizes z p) u * factors p (prizes z p) v)] at hg
  apply (Letters.energy_le hz _ p).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
  simp only [mul_sum]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  have hx := linear_product hm hz hp d p x
  have hy := linear_product hm hz hp d p y
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
    (prod_nonneg fun _ _ ↦ abs_nonneg _)).trans
  exact le_of_eq (by ring)

end
end
end Sudoku.Network.Masking
