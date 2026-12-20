module

public import Sudoku.IsolatedRows

/-! # From a saving on disjoint row supports to the sparse polydisc estimate -/

namespace Sudoku.Network.Disc
@[expose] public section
open Finset Real Filter Mesh
open Masking (observable level joint interval lower)
open scoped Classical
noncomputable section
variable {m A : ℕ} {z : Cell m → ℂ}

def Saving (T : ℕ) (δ : ℝ) (z : Cell m → ℂ) : Prop :=
  ∀ (d : Fin m) (p : Mask m) (I : Finset (Fin m)), I ⊆ candidates T p → Independent p I →
    remainingSum z d p ≤ δ ^ I.card * (fees p * Letters.rowCost d p)

def discount := (rate ^ loss limit)⁻¹

theorem discount_pos : 0 < discount := inv_pos.mpr (pow_pos (zero_lt_one.trans_le rate_ge) _)

theorem Good.ordinary (h : Good z) (hs : Saving limit Disc.discount z)
    (p : Mask m) (he : ¬ exceptional p) (hr : ¬ repeated limit p) :
    rate ^ markCount p * outputEnergy (observable z) p ≤ majorant p := by
  have hrp := zero_lt_one.trans_le rate_ge
  by_cases hp : Paired p
  · obtain ⟨I,hI,hi,hc⟩ := many_rows hp he hr
    let d : Fin m := ⟨0,lt_of_lt_of_le (by decide) h.near.dim⟩
    have hd := h.discount d p (pow_nonneg discount_pos.le _) (hs d p I hI hi)
    apply (mul_le_mul_of_nonneg_left hd (pow_nonneg hrp.le _)).trans
    rw [← mul_assoc,Disc.discount,inv_pow,← pow_mul,mul_comm (loss limit)]
    apply mul_le_of_le_one_left (majorant_nn p)
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact pow_le_pow_right₀ rate_ge hc
  obtain ⟨s,ha⟩ := not_forall.mp hp
  have hc (x : Labels m) : coefficient z p x = 0 :=
    prod_eq_zero (mem_univ s) (by rw [centredRatio,marginal_single h.near.nonzero
      (not_ne_iff.mp ha),zero_div])
  apply (mul_le_mul_of_nonneg_left (gram z p) (pow_nonneg hrp.le _)).trans
  simpa [hc] using majorant_nn p

theorem level_eventually : ∀ᶠ m : ℕ in atTop, ∀ A < lower m,
    ∀ z : Cell m → ℂ, Good z → Saving limit discount z →
      ∑ p ∈ level m A, outputEnergy (observable z) p ≤ (2 + allowance limit) * (1/2:ℝ)^A := by
  filter_upwards [mass_eventually,exceptional_eventually,repeated_eventually limit_pos]
    with m hm he hr A ha z hz hs
  let P := level m A
  let Q := P.filter fun p ↦ ¬ exceptional p ∧ ¬ repeated limit p
  have hq : ∑ p ∈ Q, outputEnergy (observable z) p ≤ (1/2:ℝ)^A := by
    apply geometric
    rw [mul_sum]
    apply le_trans _ (le_trans (sum_le_sum_of_subset_of_nonneg (show Q ⊆ P from filter_subset ..)
      (fun p _ _ ↦ majorant_nn p)) (hm A ha))
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
    simpa only [(mem_filter.mp hp).2] using hz.ordinary hs p h₁ h₂
  apply le_trans _ ((add_le_add (add_le_add (he A ha) (hr A ha)) hq).trans_eq (by ring))
  unfold Q P
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hn := majorant_nn p
  have hu := hz.energy p
  split_ifs <;> first | linarith | tauto

theorem disc_of_saving (hs : ∀ᶠ m : ℕ in atTop, ∀ z : Cell m → ℂ, Good z → Saving limit discount z) :
    Masking.DiscBound := by
  have hn := allowance_nn limit
  refine ⟨√((2 + allowance limit) * 2),by positivity,?_⟩
  filter_upwards [growth_large,eventually_ge_atTop 2,level_eventually,hs]
    with m hg hm hA h F hf u hu z hz
  have hw := good_freeze hm hg.1 hf hu hz
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [Masking.joint_interval,sq_sqrt (by positivity),Nat.Ico_zero_eq_range]
  apply (sum_le_sum fun A ha ↦ hA A (mem_range.mp ha) _ hw (h _ hw)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [geom_sum_mul (1/2 : ℝ) (lower m),show 0 ≤ (1/2:ℝ)^(lower m) by positivity]

end
end
end Sudoku.Network.Disc
