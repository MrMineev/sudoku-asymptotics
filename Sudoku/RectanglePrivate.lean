module

public import Sudoku.RectangleExceptional
public import Sudoku.DiscSaving
import Mathlib.Tactic.Ring

/-! # Private pair edges after excluding rows incident to any nonpair -/

namespace Sudoku.Rect.Stack.Masks
@[expose] public section
open Finset Network Network.Disc Parallel
open scoped Classical
noncomputable section
variable {m T : ℕ} {p : Mask m} {i : Fin m}

def affected (p : Mask m) :=
  (univ.filter fun s ↦ (Network.active p s).card ≠ 2).biUnion (Network.active p)

def excluded (T : ℕ) (p : Mask m) :=
  (univ.filter fun i ↦ T < (p i).card).biUnion p ∪
    ((affected p).filter fun i ↦ (p i).card ≤ T).biUnion p

theorem excluded_card (T : ℕ) (p : Mask m) :
    (excluded T p).card ≤ heavy T p + T * nonpairs p := by
  have ht : (affected p).card ≤ nonpairs p := by
    unfold affected nonpairs nonpair
    apply card_biUnion_le.trans
    rw [sum_filter]
    simp
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · unfold heavy excess
    rw [← sum_filter]
    exact card_biUnion_le
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun i hi ↦ (mem_filter.mp hi).2)).trans
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left T ((card_filter_le ..).trans ht)

theorem clean_row {s : Symbol m} (hi : i ∈ Network.active p s) (hs : s ∉ excluded T p) :
    (p i).card ≤ T ∧ ∀ r ∈ p i, (Network.active p r).card = 2 := by
  have ht : (p i).card ≤ T := le_of_not_gt fun e ↦ hs (mem_union_left _
    (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,incidence.mp hi⟩))
  refine ⟨ht,?_⟩
  intro r hr
  by_contra hn
  exact hs (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨r,mem_filter.mpr ⟨mem_univ _,hn⟩,incidence.mpr hr⟩,ht⟩,incidence.mp hi⟩))

theorem private_count (T : ℕ) (p : Mask m) :
    markCount p ≤ nonpairs p + 2 * (heavy T p + T * nonpairs p +
      (twins T p).card + (candidates T p).card * T) := by
  let S := univ.filter fun s ↦ (Network.active p s).card = 2
  have hx : markCount p ≤ nonpairs p + 2 * S.card := by
    rw [← sum_active,nonpairs,mul_comm 2,← smul_eq_mul,← sum_const]
    unfold S
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro s _
    unfold nonpair
    split_ifs <;> omega
  apply hx.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have hu : S ⊆ excluded T p ∪ twins T p ∪ (candidates T p).biUnion p := by
    intro s hs
    by_cases hb : s ∈ excluded T p ∪ twins T p
    · exact mem_union_left _ hb
    obtain ⟨i,j,hi,he⟩ := card_eq_two.mp (mem_filter.mp hs).2
    have h₁ : i ∈ Network.active p s := by rw [he]; simp
    have h₂ : j ∈ Network.active p s := by rw [he]; simp
    have hn : s ∉ excluded T p := fun e ↦ hb (mem_union_left _ e)
    obtain ⟨ht,hp⟩ := clean_row h₁ hn
    apply mem_union_right
    refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ht,hp,s,incidence.mp h₁,j,hi,he,?_⟩,
      incidence.mp h₁⟩
    intro r hr hj
    obtain ⟨hne,hr⟩ := mem_erase.mp hr
    apply hb
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,i,j,r,hi,hne.symm,ht,(clean_row h₂ hn).1,he,?_⟩
    symm
    apply eq_of_subset_of_card_le (insert_subset (incidence.mpr hr)
      (singleton_subset_iff.mpr (incidence.mpr hj)))
    rw [hp r hr,card_pair hi]
  apply ((card_le_card hu).trans (card_union_le ..)).trans
  apply Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_right (excluded_card ..) _))
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := candidates T p) (fun i hi ↦ (mem_filter.mp hi).2.small)

theorem private_rows (he : ¬ unusual p) (hr : ¬ repeated rowCut p) :
    ∃ I ⊆ candidates rowCut p, Independent p I ∧ markCount p ≤ I.card * loss rowCut := by
  obtain ⟨I,hI,hp,hc⟩ := select_rows (candidates rowCut p) (Subset.refl _)
  refine ⟨I,hI,hp,?_⟩
  have ht := private_count rowCut p
  have hl := Nat.le_mul_of_pos_left (nonpairs p) rowCut_pos
  have hu : (candidates rowCut p).card * rowCut * 4 ≤ I.card * loss rowCut :=
    (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right rowCut hc)).trans_eq (by unfold loss; ring)
  unfold unusual at he
  unfold repeated at hr
  omega

end
end
end Sudoku.Rect.Stack.Masks
