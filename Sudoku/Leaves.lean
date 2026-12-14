module

public import Sudoku.Diagrams

/-! # A diagram with a vertex of degree one vanishes -/

namespace Sudoku
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

/-- A degree-one vertex on the side selected by `v`, incident only to `e`. -/
def Leaf (E : Finset (Cell m)) (v : Cell m → Fin m) (e : Cell m) : Prop :=
  e ∈ E ∧ ∀ d ∈ E, v d = v e → d = e

private theorem sum_leaf {E : Finset (Cell m)} {v : Cell m → Fin m} {e : Cell m}
    (h : Leaf E v e) (g : Cell m → Skeleton m → ℝ) (hg : ∑ a, g e a = 0) :
    ∑ s : Side m, ∏ d ∈ E, g d (s (v d)) = 0 := by
  let split := Equiv.piSplitAt (v e) (fun _ ↦ Skeleton m)
  rw [← split.symm.sum_comp (fun s : Side m ↦ ∏ d ∈ E, g d (s (v d))),
    Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro t _
  have hne (d : Cell m) (hd : d ∈ E.erase e) : v d ≠ v e :=
    fun he ↦ (mem_erase.mp hd).1 (h.2 d (mem_erase.mp hd).2 he)
  let rest := ∏ d ∈ (E.erase e).attach, g d.val (t ⟨v d.val, hne d.val d.property⟩)
  calc
    _ = ∑ a : Skeleton m, g e a * rest := by
      apply sum_congr rfl
      intro a _
      rw [← mul_prod_erase E _ h.1, ← prod_attach]
      congr 1
      · simp [split]
      · apply prod_congr rfl
        intro d _
        simp [split, Equiv.piSplitAt_symm_apply, hne _ d.property]
    _ = 0 := by rw [← sum_mul, hg, zero_mul]

theorem diagram_left_leaf {E : Finset (Cell m)} {e : Cell m}
    (h : Leaf E Prod.fst e) : diagram E = 0 := by
  unfold diagram
  rw [Fintype.sum_prod_type, sum_comm]
  suffices ∀ t : Side m, ∑ s : Side m, ∏ d ∈ E, edge (s, t) d = 0 by
    simp only [this, sum_const_zero, zero_div]
  intro t
  apply sum_leaf h (fun d s ↦ centred (s.val d.2) ((t d.2).val d.1))
  apply sum_marginal_zero e.2 (fun x ↦ centred x ((t e.2).val e.1))
  simp_rw [centred_symm _ ((t e.2).val e.1)]
  exact sum_centred _

theorem diagram_right_leaf {E : Finset (Cell m)} {e : Cell m}
    (h : Leaf E Prod.snd e) : diagram E = 0 := by
  unfold diagram
  rw [Fintype.sum_prod_type]
  suffices ∀ s : Side m, ∑ t : Side m, ∏ d ∈ E, edge (s, t) d = 0 by
    simp only [this, sum_const_zero, zero_div]
  intro s
  apply sum_leaf h (fun d t ↦ centred ((s d.1).val d.2) (t.val d.1))
  exact sum_marginal_zero e.1 _ (sum_centred _)

def NoLeaves (E : Finset (Cell m)) : Prop :=
  (∀ e, ¬ Leaf E Prod.fst e) ∧ (∀ e, ¬ Leaf E Prod.snd e)

theorem diagram_vanish {E : Finset (Cell m)} (h : ¬NoLeaves E) : diagram E = 0 := by
  by_contra hne
  exact h ⟨fun _ he ↦ hne (diagram_left_leaf he), fun _ he ↦ hne (diagram_right_leaf he)⟩

def graphs (m : ℕ) :=
  ((univ : Finset (Cell m)).powerset.erase ∅).filter NoLeaves

theorem Q_graphs (m : ℕ) [NeZero m] :
    Q m = 1 + ∑ E ∈ graphs m, diagram E := by
  rw [Q_expansion, ← add_sum_erase _ _ (show ∅ ∈ (univ : Finset (Cell m)).powerset by simp),
    diagram_empty]
  congr 1
  symm
  exact sum_subset (filter_subset _ _) fun E hE h ↦
    diagram_vanish fun hn ↦ h (mem_filter.mpr ⟨hE, hn⟩)

end
end
end Sudoku
