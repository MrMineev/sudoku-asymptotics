module

public import Sudoku.RectanglePatterns

/-! # Separate the physical margins from the alphabet used to name the sites -/

namespace Sudoku.Rect
@[expose] public section
open Mesh Finset
open scoped Classical
noncomputable section
variable {m k h n a b c d : ℕ}

def byRow (x y : ℕ) : Option (Fin b) → ℕ
  | none => x
  | some _ => y

def smallModel (m k : ℕ) (w : List (Index a b)) :=
  matching m (byRow (m-k) 1) (fun _ ↦ 1) w

def tableModel (m k h : ℕ) (w : List (Index a b)) :=
  matching (volume m h) (byRow (m*(m*(m-k)-h)) (m^2)) (fun _ ↦ m^2-h) w

def modelLog (m k h : ℕ) (w : List (Index a b)) :=
  ↑(m^2-m*h) * wordLog (smallModel m k) w.length w +
    ↑(h*(m-(w.map Prod.snd).toFinset.card)) * wordLog (smallModel (m-1) k) w.length w -
    wordLog (tableModel m k h) w.length w

def momentProduct {J : Type} [DecidableEq J] (x : J → ℕ) (w : List J) :=
  ∏ e ∈ w.toFinset, exactMoment (x e) (w.count e)

def modelMoment (m k h : ℕ) (w : List (Index a b)) :=
  momentProduct (fun e ↦ byRow (m*(m-k)-h) m e.1) w

def modelTerm (m k h : ℕ) (t : Fin n → Index a b) :=
  let w := (List.ofFn t).reverse
  modelMoment m k h w * wordExp (modelLog m k h) w.length w

theorem modelLog_eq (hh : h < m) (hk : k < m) :
    modelLog (a := m) (b := k) m k h = differenceJet h := by
  have hr : rows m k h = byRow (m*(m*(m-k)-h)) (m^2) := by
    funext r
    cases r <;> simp [rows,deg,target,byRow,sq]
  have hc : cols m k h = fun _ ↦ m^2-h := funext (target_col hh hk)
  have hs (u : ℕ) : copies (k := k) u = byRow (u-k) 1 := by
    funext r; cases r <;> rfl
  funext w
  unfold modelLog differenceJet tableMatching symbolMatching tableModel smallModel
  rw [hr,hc,hs,hs]

theorem momentProduct_tuple {J : Type} [DecidableEq J] [Fintype J] (x : J → ℕ) (t : Fin n → J) :
    momentProduct x (List.ofFn t).reverse = ∏ e, exactMoment (x e) (multiplicityAt t e) := by
  rw [momentProduct,prod_subset (subset_univ _)]
  · simp only [List.count_reverse,List.count_ofFn,multiplicityAt]
  intro j _ hj
  rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hj),exactMoment]

theorem modelTerm_eq (hh : h < m) (hk : k < m) (t : Fin n → Index m k) :
    modelTerm m k h t = weightedJet h t := by
  simp only [modelTerm,weightedJet,ratioJet,modelLog_eq hh hk]
  congr 1
  rw [modelMoment,momentProduct_tuple,siteMoment]
  apply prod_congr rfl
  rintro ⟨_|i,j⟩ _ <;> rfl

theorem falling_map {A B : Type} [DecidableEq A] [DecidableEq B] (f : A ↪ B)
    {r : A → ℕ} {s : B → ℕ} (he : ∀ i, s (f i) = r i) (w : List A) :
    falling s (w.map f) = falling r w := by
  have hf : (w.map f).toFinset = w.toFinset.image f := by ext; simp
  rw [falling,hf,prod_image f.injective.injOn,falling]
  exact prod_congr rfl fun i _ ↦ by rw [he,List.count_map_of_injective w f f.injective i]

theorem byRow_map (r : Option (Fin b) ↪ Option (Fin d)) (hr : r none = none)
    (x y : ℕ) (i : Option (Fin b)) : byRow x y (r i) = byRow x y i := by
  cases i with
  | none => rw [hr]; rfl
  | some i =>
    cases he : r (some i) with
    | some j => rfl
    | none => cases r.injective (he.trans hr.symm)

theorem matching_map (r : Option (Fin b) ↪ Option (Fin d)) (s : Fin a ↪ Fin c)
    (hr : r none = none) (u x y z : ℕ) (w : List (Index a b)) :
    matching u (byRow x y) (fun _ ↦ z) (w.map (Prod.map r s)) =
      matching u (byRow x y) (fun _ ↦ z) w := by
  have hr' : Prod.fst ∘ Prod.map r s = r ∘ Prod.fst := rfl
  have hs' : Prod.snd ∘ Prod.map r s = s ∘ Prod.snd := rfl
  rw [matching,matching,List.map_map,List.map_map,hr',hs',← List.map_map,← List.map_map,
    falling_map r (byRow_map r hr x y),
    falling_map s (r := fun _ ↦ z) (s := fun _ ↦ z) (fun _ ↦ rfl),List.length_map]

theorem modelLog_map (r : Option (Fin b) ↪ Option (Fin d)) (s : Fin a ↪ Fin c)
    (hr : r none = none) (m k h : ℕ) (w : List (Index a b)) :
    modelLog m k h (w.map (Prod.map r s)) = modelLog m k h w := by
  have hs : ((w.map (Prod.map r s)).map Prod.snd).toFinset =
      (w.map Prod.snd).toFinset.image s := by ext; simp; grind
  have he (u : ℕ) (v : List (Index a b)) :
      smallModel u k (v.map (Prod.map r s)) = smallModel u k v :=
    matching_map r s hr _ _ _ _ _
  have ht (v : List (Index a b)) :
      tableModel m k h (v.map (Prod.map r s)) = tableModel m k h v :=
    matching_map r s hr _ _ _ _ _
  rw [modelLog,hs,card_image_of_injective _ s.injective,List.length_map,
    wordLog_map _ (he m),wordLog_map _ (he (m-1)),wordLog_map _ ht]
  rfl

theorem wordExp_map {A B : Type} {F : List A → ℂ} {G : List B → ℂ}
    (f : A → B) (hf : ∀ u, G (u.map f) = F u) (w : List A) (n : ℕ) :
    wordExp G n (w.map f) = wordExp F n w := by
  induction n generalizing w with
  | zero => cases w <;> rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons e w =>
      rw [List.map_cons,wordExp,wordExp,splitWords_map]
      apply splitWords_congr
      intro u v _
      rw [← List.map_cons,hf,ih]

theorem momentProduct_map {A B : Type} [DecidableEq A] [DecidableEq B] (f : A ↪ B)
    {r : A → ℕ} {s : B → ℕ} (he : ∀ i, s (f i) = r i) (w : List A) :
    momentProduct s (w.map f) = momentProduct r w := by
  have hf : (w.map f).toFinset = w.toFinset.image f := by ext; simp
  rw [momentProduct,hf,prod_image f.injective.injOn,momentProduct]
  exact prod_congr rfl fun i _ ↦ by rw [he,List.count_map_of_injective w f f.injective i]

theorem modelTerm_map (r : Option (Fin b) ↪ Option (Fin d)) (s : Fin a ↪ Fin c)
    (hr : r none = none) (m k h : ℕ) (t : Fin n → Index a b) :
    modelTerm m k h (Prod.map r s ∘ t) = modelTerm m k h t := by
  simp only [modelTerm,← List.map_ofFn,← List.map_reverse,List.length_map,
    wordExp_map _ (modelLog_map r s hr m k h)]
  congr 1
  exact momentProduct_map (r.prodMap s) (s := fun e ↦ byRow (m*(m-k)-h) m e.1)
    (r := fun e ↦ byRow (m*(m-k)-h) m e.1) (fun e ↦ byRow_map r hr _ _ e.1) _

end
end
end Sudoku.Rect
