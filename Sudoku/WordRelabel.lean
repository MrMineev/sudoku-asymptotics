module

public import Sudoku.LabelPattern
import Mathlib.Data.Fintype.Fin

/-! # Invariance of the arithmetic expansion under row and column embeddings -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {J K : Type} {m k n : ℕ}

theorem countProduct_map [DecidableEq J] [DecidableEq K] (f : J ↪ K)
    (a : ℕ → ℂ) (w : List J) :
    countProduct a (w.map f) = countProduct a w := by
  have he : (w.map f).toFinset = w.toFinset.image f := by ext; simp
  rw [countProduct,he,prod_image f.injective.injOn,countProduct]
  exact prod_congr rfl fun j _ ↦ congrArg a (List.count_map_of_injective w f f.injective j)

theorem splitWords_map (f : J → K) (w : List J) (F : List K → List K → ℂ) :
    splitWords (w.map f) F = splitWords w (fun u v ↦ F (u.map f) (v.map f)) := by
  induction w generalizing F with
  | nil => rfl
  | cons e w ih =>
    rw [List.map_cons,splitWords,ih,ih,splitWords]
    rfl

theorem wordLog_map {A : List J → ℂ} {B : List K → ℂ} (f : J → K)
    (h : ∀ u, B (u.map f) = A u) (w : List J) (r : ℕ) :
    wordLog B r (w.map f) = wordLog A r w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    cases w with
    | nil => rfl
    | cons e w =>
      rw [List.map_cons,wordLog,wordLog,splitWords_map]
      rw [← List.map_cons,h]
      congr 1
      apply splitWords_congr
      intro u v _
      rw [← List.map_cons,ih,h]
      cases u <;> rfl

variable [DecidableEq J] [DecidableEq K]

theorem wordMatching_map (f g : J ↪ K) (m d : ℕ) (w : List (J × J)) :
    wordMatching m d (w.map (Prod.map f g)) = wordMatching m d w := by
  have he : Prod.fst ∘ (Prod.map f g) = f ∘ Prod.fst := rfl
  have hh : Prod.snd ∘ (Prod.map f g) = g ∘ Prod.snd := rfl
  rw [wordMatching,List.map_map,List.map_map,he,hh,← List.map_map,← List.map_map,
    countProduct_map,countProduct_map,List.length_map]
  rfl

theorem wordRatio_map (f g : J ↪ K) (m : ℕ) (w : List (J × J)) :
    wordRatio m (w.map (Prod.map f g)) = wordRatio m w := by
  rw [wordRatio,List.length_map,wordLog_map _ (wordMatching_map f g m 1),
    wordLog_map _ (wordMatching_map f g m (m^2))]
  rfl

theorem wordPower_map (f g : J ↪ K) (m r : ℕ) (w : List (J × J)) :
    wordPower m r (w.map (Prod.map f g)) = wordPower m r w := by
  induction r generalizing w with
  | zero => exact wordRatio_map f g m w
  | succ r ih =>
    rw [wordPower,splitWords_map,wordPower]
    apply splitWords_congr
    intro u v _
    rw [ih,wordRatio_map]

def wordTerm (m r : ℕ) (t : Fin n → Cell k) :=
  let w := (List.ofFn t).reverse
  countProduct (exactMoment m) w * wordPower m r w

theorem wordTerm_same {t : Fin n → Cell k} {s : Fin n → Cell m}
    (hk : k ≤ m) (h : samePattern t s) (r : ℕ) :
    wordTerm m r s = wordTerm m r t := by
  obtain ⟨f,hf⟩ := h.1.extend hk
  obtain ⟨g,hg⟩ := h.2.extend hk
  have he : s = Prod.map f g ∘ t := funext fun i ↦
    Prod.ext (congrFun hf i).symm (congrFun hg i).symm
  let a : Cell k ↪ Cell m := f.prodMap g
  rw [he]
  simp only [wordTerm,← List.map_ofFn,← List.map_reverse,wordPower_map]
  exact congrArg (· * _) (countProduct_map a _ _)

theorem wordTerm_singleton (m r : ℕ) {t : Fin n → Cell k} (h : ¬ repeated t) :
    wordTerm m r t = 0 := by
  unfold repeated at h
  push Not at h
  obtain ⟨e,he⟩ := h
  simp only [wordTerm,countProduct]
  apply mul_eq_zero.mpr
  left
  have hc : (List.ofFn t).reverse.count e = 1 := by
    rw [List.count_reverse,List.count_ofFn]
    exact he
  have hm : e ∈ (List.ofFn t).reverse :=
    List.count_pos_iff.mp (by omega)
  exact prod_eq_zero (List.mem_toFinset.mpr hm) (by rw [hc]; rfl)

theorem wordSum_all (m r n : ℕ) : wordSum m r n =
    ∑ t : Fin n → Cell m, wordTerm m r t := by
  symm
  exact (sum_subset (filter_subset (repeated (J := Cell m)) univ)
    (fun t ht h ↦ wordTerm_singleton m r (fun hr ↦ h (mem_filter.mpr ⟨ht,hr⟩)))).symm

end
end
end Sudoku.Mesh
