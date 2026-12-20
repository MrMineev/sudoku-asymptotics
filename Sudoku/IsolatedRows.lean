module

public import Sudoku.ParallelMass

/-! # A linear number of disjoint row supports with a private link -/

namespace Sudoku.Network.Disc
@[expose] public section
open Finset Parallel
open scoped Classical
noncomputable section
variable {m T : ℕ} {p : Mask m} {i j : Fin m}

def touched (p : Mask m) :=
  (univ.filter fun s ↦ 2 < (active p s).card).biUnion (active p)

def bad (T : ℕ) (p : Mask m) :=
  (univ.filter fun i ↦ T < (p i).card).biUnion p ∪
    ((touched p).filter fun i ↦ (p i).card ≤ T).biUnion p

theorem bad_card (T : ℕ) (p : Mask m) :
    (bad T p).card ≤ heavy T p + T * largeSymbols p := by
  have ht : (touched p).card ≤ largeSymbols p := by
    unfold touched largeSymbols excess
    rw [← sum_filter]
    exact card_biUnion_le
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · unfold heavy excess
    rw [← sum_filter]
    exact card_biUnion_le
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun i hi ↦ (mem_filter.mp hi).2)).trans
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left T ((card_filter_le ..).trans ht)

theorem clean (h : Paired p) {s : Symbol m} (hi : i ∈ active p s) (hs : s ∉ bad T p) :
    (p i).card ≤ T ∧ ∀ r ∈ p i, (active p r).card = 2 := by
  have ht : (p i).card ≤ T := le_of_not_gt fun e ↦ hs (mem_union_left _
    (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,incidence.mp hi⟩))
  refine ⟨ht,?_⟩
  intro r hr
  have hn : (active p r).card ≤ 2 := le_of_not_gt fun e ↦ hs (mem_union_right _
    (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨r,mem_filter.mpr ⟨mem_univ _,e⟩,incidence.mpr hr⟩,ht⟩,incidence.mp hi⟩))
  have hp := card_pos.mpr (show (active p r).Nonempty from ⟨i,incidence.mpr hr⟩)
  have := h r
  omega

structure Eligible (T : ℕ) (p : Mask m) (i : Fin m) : Prop where
  small : (p i).card ≤ T
  pairs : ∀ s ∈ p i, (active p s).card = 2
  link : ∃ s ∈ p i, ∃ j, i ≠ j ∧ active p s = {i,j} ∧ ∀ r ∈ (p i).erase s, r ∉ p j

def candidates (T : ℕ) (p : Mask m) := univ.filter (Eligible T p)

theorem eligible_edge (h : Paired p) {s : Symbol m} (hi : i ≠ j)
    (he : active p s = {i,j}) (hs : s ∉ bad T p) (hn : s ∉ twins T p) : Eligible T p i := by
  have h₁ : i ∈ active p s := by rw [he]; simp
  have h₂ : j ∈ active p s := by rw [he]; simp
  obtain ⟨ht,hp⟩ := clean h h₁ hs
  refine ⟨ht,hp,s,incidence.mp h₁,j,hi,he,?_⟩
  intro r hr hj
  obtain ⟨hne,hr⟩ := mem_erase.mp hr
  apply hn
  refine mem_filter.mpr ⟨mem_univ _,i,j,r,hi,hne.symm,ht,(clean h h₂ hs).1,he,?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset (incidence.mpr hr)
    (singleton_subset_iff.mpr (incidence.mpr hj)))
  rw [hp r hr,card_pair hi]

theorem candidate_count (h : Paired p) (T : ℕ) :
    markCount p ≤ largeSymbols p + 2 * (heavy T p + T * largeSymbols p +
      (twins T p).card + (candidates T p).card * T) := by
  let S := univ.filter fun s ↦ (active p s).card = 2
  have hx : markCount p ≤ largeSymbols p + 2 * S.card := by
    rw [← sum_active,largeSymbols,mul_comm 2,← smul_eq_mul,← sum_const]
    unfold S
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro s _
    have := h s
    unfold excess
    split_ifs <;> omega
  apply hx.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have hu : S ⊆ bad T p ∪ twins T p ∪ (candidates T p).biUnion p := by
    intro s hs
    by_cases hb : s ∈ bad T p ∪ twins T p
    · exact mem_union_left _ hb
    obtain ⟨i,j,hi,he⟩ := card_eq_two.mp (mem_filter.mp hs).2
    have ht := eligible_edge h hi he (fun e ↦ hb (mem_union_left _ e))
      (fun e ↦ hb (mem_union_right _ e))
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ht⟩,
      incidence.mp (by rw [he]; simp)⟩)
  apply ((card_le_card hu).trans (card_union_le ..)).trans
  apply Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_right (bad_card ..) _))
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := candidates T p) (fun i hi ↦ (mem_filter.mp hi).2.small)

def Independent (p : Mask m) (I : Finset (Fin m)) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (p i) (p j)

theorem select_rows (R : Finset (Fin m)) (h : R ⊆ candidates T p) :
    ∃ I ⊆ R, Independent p I ∧ R.card ≤ I.card * (2*T) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · exact ⟨∅,Subset.refl _,by simp [Independent],by simp⟩
    have he := (mem_filter.mp (h hi)).2
    let N := (p i).biUnion (active p)
    have hn : N.card ≤ 2*T := by
      apply card_biUnion_le.trans
      rw [sum_congr rfl he.pairs,sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ he.small
    obtain ⟨s,hs,_⟩ := he.link
    have ht : i ∈ N := mem_biUnion.mpr ⟨s,hs,incidence.mpr hs⟩
    have hs' : R \ N ⊂ R :=
      ⟨sdiff_subset,fun e ↦ (mem_sdiff.mp (e hi)).2 ht⟩
    obtain ⟨I,hI,hp,hc⟩ := ih _ hs' (hs'.1.trans h)
    have hd (j) (hj : j ∈ I) : Disjoint (p i) (p j) :=
      disjoint_left.mpr fun s h₁ h₂ ↦
        (mem_sdiff.mp (hI hj)).2 (mem_biUnion.mpr ⟨s,h₁,incidence.mpr h₂⟩)
    refine ⟨insert i I,insert_subset hi (hI.trans hs'.1),?_,?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · contradiction
      · exact hd _ hy'
      · exact (hd _ hx').symm
      exact hp x hx' y hy' hxy
    rw [card_insert_of_notMem (fun e ↦ (mem_sdiff.mp (hI e)).2 ht),add_mul,one_mul]
    have hb : R ⊆ R \ N ∪ N := by intro x hx; simp [hx]
    exact ((card_le_card hb).trans (card_union_le ..)).trans (Nat.add_le_add hc hn)

def loss (T : ℕ) := 8 * T^2

theorem many_rows (h : Paired p) (he : ¬ exceptional p) (hr : ¬ repeated limit p) :
    ∃ I ⊆ candidates limit p, Independent p I ∧ markCount p ≤ I.card * loss limit := by
  obtain ⟨I,hI,hp,hc⟩ := select_rows (candidates limit p) (Subset.refl _)
  refine ⟨I,hI,hp,?_⟩
  have ht := candidate_count h limit
  have hl := Nat.le_mul_of_pos_left (largeSymbols p) limit_pos
  have hu : (candidates limit p).card * limit * 4 ≤ I.card * loss limit :=
    (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right limit hc)).trans_eq (by unfold loss; ring)
  unfold exceptional at he
  unfold repeated at hr
  omega

end
end
end Sudoku.Network.Disc
