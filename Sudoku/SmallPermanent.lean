module

public import Sudoku.MeshWindow

/-! # Damping for zero centres, including singular phases -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Real Letters Mesh
open SymbolAction (Positions)
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

def damping (z : Cell m → ℂ) := exp (-rectEnergy (permMatrix z) / (256 * m))

def prefactor (m : ℕ) := (m.factorial : ℝ)^(m^2) * exp (-20 * (m : ℝ)^2)

theorem small_mark (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hp : modulus z ≤ exp (-40)) (I : Finset (Fin m)) (v : Fin m → Fin m) :
    ‖(markedMatrix z 0 I v).permanent‖ ≤
      m.factorial * exp (-20 - rectEnergy (permMatrix z) / (256 * (m : ℝ)^3)) *
        (exp 22 / m)^I.card := by
  let D := rectEnergy (permMatrix z) / (256 * (m : ℝ)^3)
  have hn : 0 ≤ D := div_nonneg (rectEnergy_nonneg _) (by positivity)
  have ht : 1/(128 * (m : ℝ)^3) * (m : ℝ)^3 ≤ 1/128 := by field_simp; exact le_rfl
  have hb := marked_bound_phase (c := 0) hm hz (le_refl (0 : ℝ)) (by simp)
    (by positivity) ht I v
  rw [show 1 / (128 * (m : ℝ)^3) * rectEnergy (permMatrix z) = 2 * D by
    unfold D; ring,add_zero,one_mul] at hb
  by_cases h : I = ∅
  · subst I
    simp only [marked_empty,card_empty,pow_zero,mul_one] at hb ⊢
    by_cases hd : 20 ≤ D
    · exact hb.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (by change -(2*D) ≤ -20-D; linarith)) (by positivity))
    rw [modulus,div_le_iff₀ (by positivity),mul_comm] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by change -40 ≤ -20-D; linarith)) (by positivity))
  have hI : (1 : ℝ) ≤ I.card := by exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr
    (nonempty_iff_ne_empty.mpr h))
  apply hb.trans
  rw [div_pow,div_pow,← exp_nat_mul,← exp_nat_mul,
    ← mul_div_assoc _ (exp _) ((m : ℝ)^I.card),
    ← mul_div_assoc _ (exp _) ((m : ℝ)^I.card),mul_assoc,mul_assoc,← exp_add,← exp_add]
  gcongr _ * exp ?_ / _
  change -(2*D) + _ ≤ -20-D + _
  linarith

theorem small_product (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hp : modulus z ≤ exp (-40)) (p : Mask m) (y : Labels m) :
    ‖symbolProduct z 0 p y‖ ≤
      prefactor m * damping z * (exp 22 / m)^markCount p := by
  rw [symbolProduct,norm_prod]
  apply (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦
    small_mark hm hz hp (active p s) (requests y s)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,
    sum_active,mul_pow,← exp_nat_mul,Nat.cast_pow,prefactor,damping,mul_assoc _ (exp _)
      (exp _),← exp_add]
  exact le_of_eq (by congr 3; field_simp; ring)

theorem flat_gram (d : Fin m) (p : Mask m) :
    ∑ x : Labels m, ∑ y : Labels m, (∏ i, |rowGram (p i) (x i) (y i)|) ≤
      (8 * (m : ℝ))^markCount p * rowCost d p := by
  have hb (s : Symbol m) : ((active p s).card : ℝ) + ∑ _y : Fin m, (1 : ℝ)^2 ≤ 2*m := by
    have h : (active p s).card ≤ m := by simpa using (active p s).card_le_univ
    simp only [one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    linarith [Nat.cast_le (α := ℝ) |>.mpr h]
  have hh := two_copies (f := fun _ _ ↦ 1) (B := fun _ ↦ 2*m) (by intros; norm_num)
    (fun i ↦ grouped_nn d (p i)) (grouped_pinned d p) hb
  simp only [factors,soloProduct,prod_const_one,one_mul,prod_pow_eq_pow_sum,sum_active,
    show 4 * (2 * (m : ℝ)) = 8*m by ring] at hh
  have he := grouped_sum d p (fun _ _ ↦ 1)
  simp only [one_mul] at he
  exact he.trans_le hh

theorem flat_row (d : Fin m) (p : Mask m) :
    rowCost d p ≤ (m * exp 4)^markCount p := by
  have hm := Fin.pos d
  have hr (i) : rowWeight m (p i).card ≤ exp 3 ^ (p i).card := by
    have hc : ((p i).card : ℝ) ≤ (m : ℝ)^2 := by
      exact_mod_cast (show (p i).card ≤ m^2 by simpa [Symbol] using (p i).card_le_univ)
    unfold rowWeight
    apply pow_le_pow_left₀ (sqrt_nonneg _)
    rw [sqrt_le_left (exp_pos _).le,div_le_iff₀ (by positivity)]
    apply mul_le_mul _ (by rwa [sqrt_le_left (by positivity)]) (sqrt_nonneg _) (by positivity)
    rw [← exp_nat_mul,← exp_nat_mul]
    apply (mul_le_mul_of_nonneg_right (show 3 ≤ exp 4 by linarith [add_one_le_exp 4])
      (exp_pos _).le).trans
    rw [← exp_add]; norm_num
  apply (row_cost_explicit d p).trans
  apply (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun i _ ↦ by unfold rowWeight; positivity) (fun i _ ↦ hr i)) (by positivity)).trans
  rw [prod_pow_eq_pow_sum,← markCount,← mul_pow,mul_assoc,← exp_add]
  norm_num

theorem small_energy (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hp : modulus z ≤ exp (-40)) (p : Mask m) :
    outputEnergy (atFrequency z 0) p ≤ (prefactor m * damping z)^2 * (exp 52)^markCount p := by
  let d : Fin m := ⟨0,hm⟩
  let B := prefactor m * damping z * (exp 22 / m)^markCount p
  have ht := (flat_gram d p).trans (mul_le_mul_of_nonneg_left (flat_row d p) (by positivity))
  apply (Letters.energy_le hz 0 p).trans
  apply le_trans (b := B^2 * ((8 * (m : ℝ))^markCount p * (m * exp 4)^markCount p))
  · apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg B))
    simp only [mul_sum]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    rw [sq B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (small_product hm hz hp p x)
      (small_product hm hz hp p y) (norm_nonneg _) ((norm_nonneg _).trans
      (small_product hm hz hp p x))) (prod_nonneg fun _ _ ↦ abs_nonneg _)
  unfold B
  rw [mul_pow,mul_assoc,← pow_mul,mul_comm (markCount p) 2,pow_mul,← mul_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [show (exp 22 / m)^2 * (8 * m * (m * exp 4)) = 8 * (exp 22^2 * exp 4) by
    field_simp,← exp_nat_mul,← exp_add]
  have he : 8 ≤ exp 4 := by
    rw [show (4 : ℝ) = 2+2 by norm_num,exp_add]
    nlinarith [add_one_le_exp 2]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [← exp_add]; norm_num

theorem mask_mass (hm : 0 < m) :
    ∑ p : Mask m, ((m : ℝ)^3)⁻¹ ^ markCount p ≤ exp 1 := by
  let t := ((m : ℝ)^3)⁻¹
  have hu : (univ : Finset (Positions m)) = (univ : Positions m).powerset := by ext; simp
  have he : ∑ S : Positions m, t^S.card = (1+t)^(m^2) := by
    have h := prod_one_add (univ : Positions m) (f := fun _ ↦ t)
    simpa only [hu,prod_const,card_univ,Fintype.card_fin] using h.symm
  simp only [markCount,← prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun _ : Fin m ↦ fun S : Positions m ↦ t^S.card)]
  change ∏ _i : Fin m, (∑ S : Positions m, t^S.card) ≤ _
  rw [he,prod_const,card_univ,Fintype.card_fin,← pow_mul,show m^2*m = m^3 by ring]
  apply (pow_le_pow_left₀ (by unfold t; positivity)
    (show 1+t ≤ exp t by linarith [add_one_le_exp t]) _).trans
  rw [← exp_nat_mul,Nat.cast_pow,show (m : ℝ)^3 * t = 1 from mul_inv_cancel₀ (by positivity)]

theorem small_joint (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1) (hp : modulus z ≤ exp (-40))
    (L U : ℕ) :
    joint (interval m L U) (atFrequency z 0) ≤
      prefactor m * damping z * exp (1 + (26 + 2 * log m) * U) := by
  let t := ((m : ℝ)^3)⁻¹
  let B := prefactor m * damping z
  have hl := log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ m)
  apply le_of_sq_le_sq _ (by unfold prefactor damping; positivity)
  rw [joint_square,mul_pow]
  apply le_trans (b := B^2 * exp ((52 + 3 * log m) * U) *
    ∑ p ∈ interval m L U, t^markCount p)
  · rw [mul_sum]
    apply sum_le_sum
    intro p h
    apply (small_energy hm hz hp p).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have ht : t = exp (-(3 * log m)) := by
      rw [exp_neg,show (3 : ℝ) = ↑(3 : ℕ) by norm_num,exp_nat_mul,exp_log (by positivity)]
    rw [ht,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
    have ha : (markCount p : ℝ) ≤ U := Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp h).2).2.le
    linarith [mul_le_mul_of_nonneg_left ha hl]
  have ht : ∑ p ∈ interval m L U, t^markCount p ≤ exp 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by unfold t; positivity)).trans
      (mask_mass hm)
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ B^2 * exp _)).trans
  rw [mul_assoc,← exp_add,← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp]
  norm_num
  linarith [mul_nonneg hl (Nat.cast_nonneg (α := ℝ) U)]

end
end
end Sudoku.Network.Masking
