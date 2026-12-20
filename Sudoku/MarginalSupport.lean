module

public import Sudoku.SymbolDecay

/-! # Support and relative bounds after centring by the complex marginals -/

namespace Sudoku.Network
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {δ : ℝ}

def used (p : Mask m) := univ.filter fun s ↦ (active p s).Nonempty

def Paired (p : Mask m) : Prop := ∀ s, (active p s).card ≠ 1

theorem Paired.count {p : Mask m} (h : Paired p) : 2 * (used p).card ≤ markCount p := by
  rw [← sum_active,mul_comm,← smul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (used p)))
  apply sum_le_sum
  intro s hs
  have hp := card_pos.mpr (mem_filter.mp hs).2
  have hn := h s
  omega

theorem paired_of_frequency {p : Mask m} {x : Labels m}
    (hp : (permMatrix z).permanent ≠ 0) (h : atFrequency z (marginal z) p x ≠ 0) :
    Paired p :=
  fun _ hs ↦ h (frequency_single hp hs x)

def markCost (δ : ℝ) := (1 + exp (9/8) / δ) * exp (9/8) / δ

theorem relative_marked (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (I : Finset (Fin m)) (v : Fin m → Fin m) :
    ‖(markedMatrix z (marginal z) I v).permanent‖ ≤
      ‖(permMatrix z).permanent‖ * (markCost δ / m)^I.card := by
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simp [marked_empty]
  have ht := marked_bound_phase (t := 0) hm hz (by positivity : 0 ≤ exp (9/8) / δ)
    (marginal_bound hz hδ hp) le_rfl (by norm_num) I v
  simp only [zero_mul,neg_zero,exp_zero,mul_one] at ht
  apply ht.trans
  have he : (1+exp (9/8)/δ) * exp (9/8) / m = δ * (markCost δ / m) := by
    unfold markCost
    field_simp
  rw [he,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold markCost; positivity)
  apply le_trans _ hp
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hδ.le h₁ (card_pos.mpr hi).ne')
    (Nat.cast_nonneg _)

theorem relative_product (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (p : Mask m) (y : Labels m) :
    ‖symbolProduct z (marginal z) p y‖ ≤
      ‖(permMatrix z).permanent‖ ^ (m^2) * (markCost δ / m)^markCount p := by
  rw [symbolProduct,norm_prod]
  apply (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦
    relative_marked hm hz hδ h₁ hp (active p s) (requests y s)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,sum_active]

theorem relative_frequency (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (p : Mask m) (x : Labels m) :
    ‖atFrequency z (marginal z) p x‖ ≤ if Paired p then
      ‖(permMatrix z).permanent‖ ^ (m^2) * (markCost δ / m)^markCount p *
        ∑ y, ‖response p x y‖ else 0 := by
  split
  · rw [frequency_factor,norm_div,show ‖∏ e, z e ^ m‖ = 1 by simp [norm_prod,norm_pow,hz],
      div_one,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (relative_product hm hz hδ h₁ hp p y) (norm_nonneg _)
  · rename_i hu
    have hn := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hp)
    exact le_of_eq (norm_eq_zero.mpr (not_ne_iff.mp (fun h ↦ hu (paired_of_frequency hn h))))

end
end
end Sudoku.Network
