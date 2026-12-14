module

public import Sudoku.WordEstimate
import Mathlib.Data.Fintype.CardEmbedding

/-! # Counting tuples of labels with prescribed equality relations -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {n k m : ℕ} {t : Fin n → Fin k} {s : Fin n → Fin m}

def sameLabels (t : Fin n → Fin k) (s : Fin n → Fin m) :=
  ∀ i j, t i = t j ↔ s i = s j

def labelSet (t : Fin n → Fin k) := univ.image t

def sourceLabel (t : Fin n → Fin k) (i : Fin n) : labelSet t :=
  ⟨t i,mem_image_of_mem _ (mem_univ _)⟩

theorem source_onto (t : Fin n → Fin k) : Function.Surjective (sourceLabel t) := by
  intro j
  obtain ⟨i,_,hi⟩ := mem_image.mp j.property
  exact ⟨i,Subtype.ext hi⟩

theorem sameLabels.factor (h : sameLabels t s) :
    ∃ f : ↥(labelSet t) ↪ Fin m, ∀ i, f (sourceLabel t i) = s i := by
  obtain ⟨r,hr⟩ := (source_onto t).hasRightInverse
  have he (j : labelSet t) : t (r j) = j.val := congrArg Subtype.val (hr j)
  refine ⟨⟨s ∘ r,?_⟩,fun i ↦ (h _ _).mp (he _)⟩
  intro a b hab
  exact Subtype.ext ((he a).symm.trans (((h _ _).mpr hab).trans (he b)))

theorem sameLabels.extend (h : sameLabels t s) (hk : k ≤ m) :
    ∃ f : Fin k ↪ Fin m, f ∘ t = s := by
  obtain ⟨f,hf⟩ := h.factor
  let a := Fin.castLEEmb hk
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun x : labelSet t ↦ a x.val) f (a.injective.comp Subtype.val_injective) f.injective
  exact ⟨a.trans σ.toEmbedding,funext fun i ↦ (hσ (sourceLabel t i)).trans (hf i)⟩

theorem sameLabels.size (h : sameLabels t s) : (labelSet t).card = (labelSet s).card := by
  obtain ⟨f,hf⟩ := h.factor
  have he : labelSet s = univ.image f := by
    ext j
    rw [labelSet,mem_image,mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨_,mem_univ _,hf i⟩
    · rintro ⟨x,_,rfl⟩
      obtain ⟨i,rfl⟩ := source_onto t x
      exact ⟨i,mem_univ _,(hf i).symm⟩
  rw [he,card_image_of_injective _ f.injective,card_univ,Fintype.card_coe]

theorem label_count (t : Fin n → Fin k) (m : ℕ) :
    (∑ s : Fin n → Fin m, if sameLabels t s then (1:ℂ) else 0) =
      (m.descFactorial (labelSet t).card : ℂ) := by
  rw [sum_boole]
  congr 1
  have he : (univ.filter (sameLabels t (m := m))) =
      univ.image (fun f : ↥(labelSet t) ↪ Fin m ↦ f ∘ sourceLabel t) := by
    ext s
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      obtain ⟨f,hf⟩ := h.factor
      exact ⟨f,funext hf⟩
    · rintro ⟨f,rfl⟩ i j
      rw [Function.comp_apply,Function.comp_apply,f.injective.eq_iff,Subtype.ext_iff]
      rfl
  rw [he,card_image_of_injective,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_coe]
  intro f g h
  exact Function.Embedding.ext fun x ↦ congrFun ((source_onto t).injective_comp_right h) x

def samePattern (t : Fin n → Cell k) (s : Fin n → Cell m) :=
  sameLabels (Prod.fst ∘ t) (Prod.fst ∘ s) ∧ sameLabels (Prod.snd ∘ t) (Prod.snd ∘ s)

def patternCount (m : ℕ) (t : Fin n → Cell k) :=
  (m.descFactorial (labelSet (Prod.fst ∘ t)).card : ℂ) *
    m.descFactorial (labelSet (Prod.snd ∘ t)).card

theorem pattern_count (t : Fin n → Cell k) (m : ℕ) :
    (∑ s : Fin n → Cell m, if samePattern t s then (1:ℂ) else 0) = patternCount m t := by
  let e : ((Fin n → Fin m) × (Fin n → Fin m)) ≃ (Fin n → Cell m) :=
    { toFun := fun p i ↦ (p.1 i,p.2 i)
      invFun := fun s ↦ (Prod.fst ∘ s,Prod.snd ∘ s)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,patternCount,← label_count,← label_count,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : sameLabels (Prod.fst ∘ t) a
  · simp [samePattern,e,Function.comp_def] at h ⊢
    simp [h]
  · simp [samePattern,e,Function.comp_def] at h ⊢
    simp [h]

end
end
end Sudoku.Mesh
