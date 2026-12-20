module

public import Sudoku.Rearrange
import Mathlib.Tactic.FieldSimp

/-! # Ordering the distinct cells of a repeated tuple -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [DecidableEq J] {m n k : ℕ}

def denseWord (z : Fin n → Fin k) := ∀ i, 2 ≤ multiplicityAt z i

theorem dense_comp {p : Fin k → J} (hp : Function.Injective p) (z : Fin n → Fin k) :
    denseWord z ↔ repeated (p ∘ z) ∧ univ.image (p ∘ z) = univ.image p := by
  have hc (i : Fin k) : multiplicityAt (p ∘ z) (p i) = multiplicityAt z i := by
    simp [multiplicityAt,hp.eq_iff]
  constructor
  · intro hz
    have hs : Function.Surjective z := by
      intro i
      obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hz i))
      exact ⟨a,(mem_filter.mp ha).2⟩
    constructor
    · intro j
      by_cases h : ∃ i, p i = j
      · obtain ⟨i,rfl⟩ := h
        rw [hc]
        exact ne_of_gt (hz i)
      push Not at h
      simp [multiplicityAt,h]
    rw [← image_image,show univ.image z = univ by ext; simp [hs _]]
  rintro ⟨hr,he⟩ i
  have h := hr (p i)
  rw [hc] at h
  obtain ⟨a,_,ha⟩ := mem_image.mp (he.symm ▸ mem_image_of_mem p (mem_univ i) :
    p i ∈ univ.image (p ∘ z))
  have : 0 < multiplicityAt z i :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hp ha⟩⟩
  omega

variable [Fintype J]

theorem support_orderings (s : Finset J) (k : ℕ) :
    (∑ p : Fin k → J with Function.Injective p,
      if s = univ.image p then (1:ℂ) else 0) =
      if s.card = k then (k.factorial : ℂ) else 0 := by
  by_cases h : s.card = k
  · have e : Fin k ≃ ↥s := Fintype.equivOfCardEq (by simp [h])
    rw [ite_eq_left h,← sum_filter,← show (∑ _ : Fin k ≃ ↥s, (1:ℂ)) = k.factorial by
      simp [Fintype.card_equiv e]]
    symm
    apply sum_bij (fun a _ i ↦ (a i).val)
    · intro a _
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        Subtype.val_injective.comp a.injective⟩,?_⟩
      ext x
      constructor
      · intro hx
        exact mem_image.mpr ⟨a.symm ⟨x,hx⟩,mem_univ _,by simp⟩
      rintro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (a i).property
    · exact fun _ _ _ _ ha ↦ Equiv.ext fun i ↦ Subtype.ext (congrFun ha i)
    · intro p hp
      obtain ⟨hi,he⟩ := mem_filter.mp hp
      let f : Fin k → ↥s := fun i ↦ ⟨p i,he.symm ▸ mem_image_of_mem p (mem_univ i)⟩
      have hf : Function.Injective f :=
        fun _ _ hij ↦ (mem_filter.mp hi).2 (congrArg Subtype.val hij)
      exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf,by simp [h]⟩),mem_univ _,rfl⟩
    · intros; rfl
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro p hp
  have hn : s ≠ univ.image p := by
    rintro rfl
    exact h (by rw [card_image_of_injective _ (mem_filter.mp hp).2,card_univ,Fintype.card_fin])
  rw [ite_eq_right hn]

def supportSum (k : ℕ) (f : (Fin n → J) → ℂ) :=
  ∑ p : Fin k → J with Function.Injective p,
    ∑ z : Fin n → Fin k with denseWord z, f (p ∘ z)

theorem supportSum_eq (k : ℕ) (f : (Fin n → J) → ℂ) :
    supportSum k f / k.factorial =
      ∑ t : Fin n → J with repeated t ∧ (univ.image t).card = k, f t := by
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial:ℂ) ≠ 0)]
  calc
    _ = ∑ p : Fin k → J with Function.Injective p,
        ∑ t : Fin n → J with repeated t,
          (if univ.image t = univ.image p then (1:ℂ) else 0) * f t := by
      apply sum_congr rfl
      intro p hp
      have hi := (mem_filter.mp hp).2
      simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_filter]
      apply sum_bij (fun z _ ↦ p ∘ z)
      · exact fun z hz ↦ mem_filter.mpr ⟨mem_univ _,(dense_comp hi z).mp (mem_filter.mp hz).2⟩
      · exact fun _ _ _ _ h ↦ hi.comp_left h
      · intro t ht
        have h := (mem_filter.mp ht).2
        have hh (i : Fin n) : ∃ j, p j = t i := by
          obtain ⟨j,_,hj⟩ := mem_image.mp (h.2 ▸ mem_image_of_mem t (mem_univ i) :
            t i ∈ univ.image p)
          exact ⟨j,hj⟩
        choose z hz using hh
        have he : p ∘ z = t := funext hz
        exact ⟨z,mem_filter.mpr ⟨mem_univ _,(dense_comp hi z).mpr (he.symm ▸ h)⟩,he⟩
      · intros; rfl
    _ = _ := by
      rw [sum_comm,← filter_filter,sum_mul,sum_filter (fun t ↦ (univ.image t).card = k)]
      apply sum_congr rfl
      intro t _
      rw [← sum_mul,support_orderings,ite_mul,zero_mul,mul_comm]

theorem three_supports (hn : n ∈ Icc 1 6) (f : (Fin n → J) → ℂ) :
    (∑ t with repeated t, f t) =
      supportSum 1 f / 1 + supportSum 2 f / 2 + supportSum 3 f / 6 := by
  have h : ∀ t ∈ univ.filter (@repeated n J _), (univ.image t).card ∈ ({1,2,3} : Finset ℕ) := by
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have ha := support_le t (mem_filter.mp ht).2
    have hb : 0 < (univ.image t).card :=
      card_pos.mpr ⟨_,mem_image_of_mem t (mem_univ ⟨0,hl⟩)⟩
    simp only [mem_insert,mem_singleton]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun t ↦ (univ.image t).card) h f]
  simp only [sum_insert (by decide : (1:ℕ) ∉ ({2,3} : Finset ℕ)),
    sum_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)),sum_singleton,
    filter_filter,← supportSum_eq]
  norm_num [Nat.factorial,add_assoc]

end
end
end Sudoku.Mesh
