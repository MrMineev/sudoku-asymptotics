module

public import Sudoku.RectangleShares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The low-degree stack contribution is uniformly O((k/m)²) -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Filter Masks
open scoped Classical
noncomputable section
variable {m k h : ℕ}

def multiMasks (m k : ℕ) :=
  (lightMasks m k).filter fun p ↦ (occupied p).offDiag.Nonempty

theorem closed_multi : ClosedDegrees (multiMasks m k) := by
  intro p hp r hr
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  have hu : occupied r = occupied p := by
    ext i
    have hi : (r i).card = (p i).card := congrArg Fin.val (congrFun hr i)
    simp only [occupied,mem_filter,ne_eq,← card_eq_zero,hi]
  exact mem_filter.mpr ⟨closed_light p hp r hr,hu.symm ▸ he⟩

def realRows (hk : k ≤ m) : Finset (Fin m) :=
  univ.image fun i : Fin k ↦ splitRows hk (.inl i)

theorem padded_share (hk : k ≤ m) (p : Marks m k)
    (hp : p ∈ smallMarks (multiMasks m k)) :
    bound (pad hk p) = ∑ x ∈ (realRows hk).offDiag, Masks.share (pad hk p) x := by
  obtain ⟨hp,ha⟩ := mem_filter.mp hp
  obtain ⟨⟨i,j⟩,hx⟩ := (mem_filter.mp hp).2
  obtain ⟨hi,hj,hij⟩ := mem_offDiag.mp hx
  have hu : occupied (pad hk p) ⊆ realRows hk := by
    intro l hl
    obtain ⟨y,rfl⟩ := (splitRows hk).surjective l
    cases y with
    | inl i => exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    | inr i => simp [occupied] at hl
  have hn : (occupied (pad hk p)).offDiag.Nonempty := by
    refine ⟨(splitRows hk (.inl i),splitRows hk (.inl j)),mem_offDiag.mpr ⟨?_,?_,?_⟩⟩
    · simpa [occupied] using hi
    · simpa [occupied] using hj
    simpa using hij
  rw [Masks.share_sum _ _ hu,ite_eq_left hn,capped,pad_total,ite_eq_left ha]

theorem multi_bound (hm : 2 ≤ m) (hk : k ≤ m) (hs : ∑ q : Mask m, capped q ≤ levelCost * 2) :
    ∑ p ∈ smallMarks (multiMasks m k), bound (pad hk p) ≤
      ((k:ℝ) / m * (2 * √levelCost))^2 := by
  have hn := levelCost_nn
  rw [sum_congr rfl (padded_share hk),sum_comm]
  apply le_trans (b := ∑ _x ∈ (realRows hk).offDiag, 4 * levelCost / (m:ℝ)^2)
  · apply sum_le_sum
    intro x hx
    apply le_trans _ (pairMass_bound hm hs x (mem_offDiag.mp hx).2.2)
    rw [← sum_image (f := fun q ↦ Masks.share q x) (pad_injective hk).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Masks.share_nn _ _
  have hc : (realRows hk).card ≤ k := card_image_le.trans (by simp)
  have hd : ((realRows hk).offDiag.card : ℝ) ≤ (k:ℝ)^2 := by
    exact_mod_cast (show (realRows hk).offDiag.card ≤ k^2 by
      rw [offDiag_card,sq]; exact (Nat.sub_le ..).trans (Nat.mul_le_mul hc hc))
  rw [sum_const,nsmul_eq_mul,mul_pow,mul_pow 2,sq_sqrt hn]
  exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 4 * levelCost / (m:ℝ)^2)).trans_eq
    (by ring)

def multiConstant := 52 * √levelCost + 1

theorem multi_low : ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ f : Placement m h,
      ∑ p ∈ smallMarks (multiMasks m k), rms (read f p)^2 ≤ ((k:ℝ)/m * multiConstant)^2 := by
  filter_upwards [low_transfer,disc_masks,capped_sum,eventually_ge_atTop 2]
    with m ht hd hs hm k h hh hp hk f
  have hk' : k < m := by omega
  have hu : DiscBound (multiMasks m k) f ((k:ℝ)/m * (2 * √levelCost)) := by
    intro z hz
    obtain ⟨c,hc⟩ := hd k h hk' z hz f
    refine ⟨c,le_of_sq_le_sq ?_ (by positivity)⟩
    rw [size_sq]
    exact (sum_le_sum fun p _ ↦ hc p).trans (multi_bound hm hk'.le hs)
  apply (ht k h hh hp hk f _ closed_multi _ (by positivity) hu).trans
  apply pow_le_pow_left₀ (by positivity) _ 2
  have he : exp (-(m:ℝ)) ≤ (k:ℝ)/m := by
    rw [exp_neg,← one_div]
    exact (one_div_le_one_div_of_le (by positivity)
      (by linarith [add_one_le_exp (m:ℝ)] : (m:ℝ) ≤ exp m)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hp : (1:ℝ) ≤ k) (by positivity))
  unfold multiConstant
  linarith

theorem covered (p : Marks m k) (hp : p ∈ smallMarks (lightMasks m k)) :
    p ∈ smallMarks (multiMasks m k) ∨ ∃ i, p ∈ smallMarks (leafMasks m i) := by
  obtain ⟨hl,ha⟩ := mem_filter.mp hp
  by_cases he : (occupied p).offDiag.Nonempty
  · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,he⟩,ha⟩)
  obtain ⟨hn,hl⟩ := mem_filter.mp hl
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mem_erase.mp hn).1
  change p i ≠ ∅ at hi
  refine Or.inr ⟨i,mem_filter.mpr ⟨mem_image.mpr ⟨p i,mem_filter.mpr
    ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,hl i⟩,?_⟩,ha⟩⟩
  funext j
  by_cases hj : j = i
  · simp [hj,singleMask]
  have hz : p j = ∅ := by
    by_contra h
    exact he ⟨(j,i),mem_offDiag.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,
      mem_filter.mpr ⟨mem_univ _,hi⟩,hj⟩⟩
  simp [singleMask,Function.update_of_ne hj,emptyMask,hz]

def lowConstant := multiConstant^2 + leafConstant^2

theorem low_stack : ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ f : Placement m h,
      ∑ p ∈ smallMarks (lightMasks m k), rms (read f p)^2 ≤ ((k:ℝ)/m)^2 * lowConstant := by
  filter_upwards [multi_low,leaf_low] with m hm hl k h hh hp hk f
  let E := fun p : Marks m k ↦ rms (read f p)^2
  apply le_trans (b := (∑ p ∈ smallMarks (multiMasks m k), E p) +
    ∑ i : Fin k, ∑ p ∈ smallMarks (leafMasks m i), E p)
  · have he (P : Finset (Marks m k)) : ∑ p ∈ P, E p = ∑ p, if p ∈ P then E p else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    change ∑ p ∈ smallMarks (lightMasks m k), E p ≤ _
    simp_rw [he]
    rw [sum_comm (s := (univ : Finset (Fin k))),← sum_add_distrib]
    apply sum_le_sum
    intro p _
    have hn : 0 ≤ E p := sq_nonneg _
    have h₁ : 0 ≤ if p ∈ smallMarks (multiMasks m k) then E p else 0 := by split <;> positivity
    have h₂ (i : Fin k) (_ : i ∈ univ) :
        0 ≤ if p ∈ smallMarks (leafMasks m i) then E p else 0 := by split <;> positivity
    split
    · rename_i h
      rcases covered p h with h|⟨i,h⟩
      · rw [ite_eq_left h]
        exact le_add_of_nonneg_right (sum_nonneg h₂)
      apply le_add_of_nonneg_of_le h₁
      simpa only [ite_eq_left h] using single_le_sum h₂ (mem_univ i)
    exact add_nonneg h₁ (sum_nonneg h₂)
  apply (add_le_add (hm k h hh hp hk f) (sum_le_sum fun i _ ↦ hl k h hh hp hk f i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hu : (1:ℝ) ≤ k := by exact_mod_cast hp
  have hv : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hv (sq_nonneg _))).trans_eq
  unfold lowConstant
  ring

end
end
end Sudoku.Rect.Stack
