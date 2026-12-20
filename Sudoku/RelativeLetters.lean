module

public import Sudoku.LetterSquares

/-! # Normalized marked products with singleton savings -/

namespace Sudoku.Network
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {δ : ℝ}

def centreScale (δ : ℝ) := exp (9/8) / δ

def letterCost (δ : ℝ) := centreScale δ * Plan.constant (1+centreScale δ) / δ

def soloProduct (f : Fin m → ℝ) (I : Finset (Fin m)) (v : Fin m → Fin m) :=
  ∏ j ∈ solos I v, f (v j)

theorem relative_letters (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (I : Finset (Fin m)) (v : Fin m → Fin m) :
    ‖(markedMatrix z (marginal z) I v).permanent‖ ≤
      ‖(permMatrix z).permanent‖ * (letterCost δ / m)^I.card *
        soloProduct (letterWeight δ (centreScale δ) z I.card) I v := by
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simp [marked_empty,soloProduct,solos]
  have hH : exp (9/8) ≤ centreScale δ := le_div_self (exp_pos _).le hδ h₁
  have ht := phase_letters (t := 0) (by omega) hz hH (marginal_bound hz hδ hp)
    le_rfl (by norm_num) I v
  simp only [zero_mul,neg_zero,exp_zero,mul_one] at ht
  apply ht.trans
  have he : centreScale δ * Plan.constant (1+centreScale δ) / m = δ * (letterCost δ / m) := by
    unfold letterCost
    field_simp
  rw [he,mul_pow,← mul_assoc]
  have hn : 0 < centreScale δ := (exp_pos _).trans_le hH
  have hc : 0 ≤ letterCost δ := by unfold letterCost Plan.constant; positivity
  have hf (j : Fin m) : 0 ≤ letterFactor (centreScale δ) z (marginal z) I.card j (v j) := by
    unfold letterFactor Plan.variation
    positivity
  apply mul_le_mul _ _ (prod_nonneg fun i _ ↦ hf i) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans _ hp
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hδ.le h₁ (card_pos.mpr hi).ne')
      (Nat.cast_nonneg _)
  · exact prod_le_prod₀ (fun i _ ↦ hf i) fun j _ ↦ factor_le_weight hm hz hδ hp _ _ j (v j)

def requestWeight (δ : ℝ) (z : Cell m → ℂ) (p : Mask m) (y : Labels m) :=
  ∏ s, soloProduct (letterWeight δ (centreScale δ) z (active p s).card)
    (active p s) (requests y s)

theorem relative_letter_product (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (p : Mask m) (y : Labels m) :
    ‖symbolProduct z (marginal z) p y‖ ≤
      ‖(permMatrix z).permanent‖ ^ (m^2) * (letterCost δ / m)^markCount p *
        requestWeight δ z p y := by
  rw [symbolProduct,norm_prod]
  apply (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦
    relative_letters hm hz hδ h₁ hp (active p s) (requests y s)).trans
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum,sum_active,requestWeight]

theorem relative_letter_frequency (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (p : Mask m) (x : Labels m) :
    ‖atFrequency z (marginal z) p x‖ ≤ if Paired p then
      ‖(permMatrix z).permanent‖ ^ (m^2) * (letterCost δ / m)^markCount p *
        ∑ y, requestWeight δ z p y * ‖response p x y‖ else 0 := by
  split
  · rw [frequency_factor,norm_div,show ‖∏ e, z e ^ m‖ = 1 by simp [norm_prod,norm_pow,hz],
      div_one,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦ ?_)
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (relative_letter_product hm hz hδ h₁ hp p y) (norm_nonneg _)
  · rename_i hu
    have hn := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hp)
    exact le_of_eq (norm_eq_zero.mpr (not_ne_iff.mp (fun h ↦ hu (paired_of_frequency hn h))))

end
end
end Sudoku.Network
