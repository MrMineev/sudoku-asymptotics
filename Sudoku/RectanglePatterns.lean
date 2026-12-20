module

public import Sudoku.RectangleLabels

/-! # Ordered distinct sites classified by their row and column labels -/

namespace Sudoku.Rect
@[expose] public section
open Mesh Finset
open scoped Classical
noncomputable section
variable {b k m n l : ℕ}

def patterns (b : ℕ) : Finset (Fin b → Index 3 3) :=
  ((rowReps b ×ˢ labelReps b).image (fun ab i ↦ (ab.1 i,ab.2 i))).filter Function.Injective

def agrees (p : Fin b → Index n l) (q : Fin b → Index m k) :=
  sameRows (Prod.fst ∘ p) (Prod.fst ∘ q) ∧ sameLabels (Prod.snd ∘ p) (Prod.snd ∘ q)

def choices (m k : ℕ) (p : Fin b → Index n l) :=
  (k.descFactorial (ordinaryCount (Prod.fst ∘ p)) : ℂ) *
    m.descFactorial (labelSet (Prod.snd ∘ p)).card

theorem mem_patterns {p : Fin b → Index 3 3} :
    p ∈ patterns b ↔ (Prod.fst ∘ p) ∈ rowReps b ∧ (Prod.snd ∘ p) ∈ labelReps b ∧
      Function.Injective p := by
  rw [patterns,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨⟨a,b⟩,hab,rfl⟩,hi⟩
    exact ⟨(mem_product.mp hab).1,(mem_product.mp hab).2,hi⟩
  rintro ⟨ha,hb,hi⟩
  exact ⟨⟨(Prod.fst ∘ p,Prod.snd ∘ p),mem_product.mpr ⟨ha,hb⟩,rfl⟩,hi⟩

theorem agrees_inj {p : Fin b → Index n l} {q : Fin b → Index m k}
    (h : agrees p q) : Function.Injective p ↔ Function.Injective q := by
  have he (i j : Fin b) : p i = p j ↔ q i = q j :=
    Prod.ext_iff.trans ((and_congr (h.1.1 i j) (h.2 i j)).trans Prod.ext_iff.symm)
  simp only [Function.Injective,he]

theorem unique_pattern (hb : b ∈ Icc 1 3) (q : Fin b → Index m k) (hq : Function.Injective q) :
    ∃! p, p ∈ patterns b ∧ agrees p q := by
  obtain ⟨a,ha,ea⟩ := rowRep_exists hb (Prod.fst ∘ q)
  obtain ⟨c,hc,ec⟩ := labelRep_exists hb (Prod.snd ∘ q)
  let p := fun i ↦ (a i,c i)
  have h : agrees p q := ⟨ea,ec⟩
  refine ⟨p,⟨mem_patterns.mpr ⟨ha,hc,(agrees_inj h).mpr hq⟩,h⟩,?_⟩
  rintro t ⟨ht,he⟩
  obtain ⟨hr,hu,_⟩ := mem_patterns.mp ht
  have er := rowRep_unique hb hr ha ⟨fun i j ↦ (he.1.1 i j).trans (ea.1 i j).symm,
    fun i ↦ (he.1.2 i).trans (ea.2 i).symm⟩
  have eu := labelRep_unique hb hu hc (fun i j ↦ (he.2 i j).trans (ec i j).symm)
  exact funext fun i ↦ Prod.ext (congrFun er i) (congrFun eu i)

theorem choices_eq (m k : ℕ) (p : Fin b → Index n l) :
    (∑ q : Fin b → Index m k, if agrees p q then (1:ℂ) else 0) = choices m k p := by
  let e : ((Fin b → Option (Fin k)) × (Fin b → Fin m)) ≃ (Fin b → Index m k) :=
    { toFun := fun a i ↦ (a.1 i,a.2 i)
      invFun := fun q ↦ (Prod.fst ∘ q,Prod.snd ∘ q)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,choices,← row_count,← label_count,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  by_cases h : sameRows (Prod.fst ∘ p) a <;>
    simp [agrees,e,Function.comp_def] at h ⊢ <;> simp [h]

theorem pattern_sizes :
    (patterns 1).card = 2 ∧ (patterns 2).card = 8 ∧ (patterns 3).card = 49 := by
  decide +kernel

end
end
end Sudoku.Rect
