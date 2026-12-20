module

public import Sudoku.DenseShapes
import Mathlib.Tactic.IntervalCases

/-! # Canonical row and column patterns of the ordered support -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {k m n : ℕ}

def labelReps : (k : ℕ) → Finset (Fin k → Fin 3)
  | 1 => {![0]}
  | 2 => {![0,0], ![0,1]}
  | 3 => {![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1], ![0,1,2]}
  | _ => ∅

theorem labelRep_exists (hk : k ∈ Icc 1 3) (s : Fin k → Fin m) :
    ∃ t ∈ labelReps k, sameLabels t s := by
  obtain ⟨a,b⟩ := mem_Icc.mp hk
  interval_cases k <;> simp [labelReps,sameLabels,Fin.forall_fin_succ,eq_comm] <;>
    grind (splits := 24)

theorem labelRep_unique (hk : k ∈ Icc 1 3) {a b : Fin k → Fin 3}
    (ha : a ∈ labelReps k) (hb : b ∈ labelReps k) (h : sameLabels a b) : a = b := by
  obtain ⟨l,u⟩ := mem_Icc.mp hk
  revert a b
  interval_cases k <;>
    simp [labelReps,or_imp,forall_and,sameLabels,Fin.forall_fin_succ]

def cellReps (k : ℕ) : Finset (Fin k → Cell 3) :=
  ((labelReps k ×ˢ labelReps k).image (fun ab i ↦ (ab.1 i,ab.2 i))).filter Function.Injective

theorem mem_cellReps {p : Fin k → Cell 3} :
    p ∈ cellReps k ↔ (Prod.fst ∘ p) ∈ labelReps k ∧ (Prod.snd ∘ p) ∈ labelReps k ∧
      Function.Injective p := by
  rw [cellReps,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨⟨a,b⟩,hab,rfl⟩,hi⟩
    exact ⟨(mem_product.mp hab).1,(mem_product.mp hab).2,hi⟩
  rintro ⟨ha,hb,hi⟩
  exact ⟨⟨(Prod.fst ∘ p,Prod.snd ∘ p),mem_product.mpr ⟨ha,hb⟩,rfl⟩,hi⟩

theorem pattern_inj {p : Fin k → Cell 3} {q : Fin k → Cell m}
    (h : samePattern p q) : Function.Injective p ↔ Function.Injective q := by
  have he (i j : Fin k) : p i = p j ↔ q i = q j :=
    Prod.ext_iff.trans ((and_congr (h.1 i j) (h.2 i j)).trans Prod.ext_iff.symm)
  simp only [Function.Injective,he]

theorem cellRep_unique (hk : k ∈ Icc 1 3) (q : Fin k → Cell m) (hq : Function.Injective q) :
    ∃! p, p ∈ cellReps k ∧ samePattern p q := by
  obtain ⟨a,ha,ea⟩ := labelRep_exists hk (Prod.fst ∘ q)
  obtain ⟨b,hb,eb⟩ := labelRep_exists hk (Prod.snd ∘ q)
  let p := fun i ↦ (a i,b i)
  have h : samePattern p q := ⟨ea,eb⟩
  refine ⟨p,⟨mem_cellReps.mpr ⟨ha,hb,(pattern_inj h).mpr hq⟩,h⟩,?_⟩
  rintro t ⟨ht,he⟩
  obtain ⟨hr,hc,_⟩ := mem_cellReps.mp ht
  have er := labelRep_unique hk hr ha (fun i j ↦ (he.1 i j).trans (ea i j).symm)
  have ec := labelRep_unique hk hc hb (fun i j ↦ (he.2 i j).trans (eb i j).symm)
  exact funext fun i ↦ Prod.ext (congrFun er i) (congrFun ec i)

theorem sum_cellReps (hk : k ∈ Icc 1 3) (hm : 3 ≤ m) (z : Fin n → Fin k) (r : ℕ) :
    (∑ q : Fin k → Cell m with Function.Injective q, wordTerm m r (q ∘ z)) =
      ∑ p ∈ cellReps k, patternCount m p * wordTerm m r (p ∘ z) := by
  simp_rw [← pattern_count,sum_mul]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases hq : Function.Injective q
  · obtain ⟨p,⟨hp,h⟩,hu⟩ := cellRep_unique hk q hq
    rw [ite_eq_left hq,sum_eq_single_of_mem p hp,ite_eq_left h,one_mul]
    · exact wordTerm_same hm ⟨fun i j ↦ h.1 (z i) (z j),fun i j ↦ h.2 (z i) (z j)⟩ r
    intro t ht hn
    rw [ite_eq_right (show ¬samePattern t q from fun he ↦ hn (hu t ⟨ht,he⟩)),zero_mul]
  rw [ite_eq_right hq]
  symm
  apply sum_eq_zero
  intro p hp
  have hh : ¬samePattern p q :=
    fun he ↦ hq ((pattern_inj he).mp (mem_cellReps.mp hp).2.2)
  rw [ite_eq_right hh,zero_mul]

end
end
end Sudoku.Mesh
