module

public import Sudoku.MixedSwaps

/-! # Disjoint pairs of equal letters away from four reserved positions -/

namespace Sudoku.SymbolAction
@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section
variable {m : ℕ}

abbrev Pair (m : ℕ) := Symbol m × Symbol m
def ends (p : Pair m) : Finset (Symbol m) := {p.1,p.2}

theorem matching (x : X m) (D : Finset (Symbol m)) (n : ℕ)
    (hn : D.card + 2*n + m ≤ m^2) :
    ∃ S : Finset (Pair m), S.card = n ∧
      (∀ p ∈ S, p.1 ≠ p.2 ∧ x.val p.1 = x.val p.2 ∧ Disjoint (ends p) D) ∧
      (S : Set (Pair m)).Pairwise (fun p q ↦ Disjoint (ends p) (ends q)) := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨S,hS,hs,hp⟩ := ih (by omega)
    let U := D ∪ S.biUnion ends
    have hu : U.card ≤ D.card + 2*n := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add_left
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _p ∈ S, 2 := sum_le_sum fun p _ ↦ (card_insert_le _ _).trans (by simp)
        _ = _ := by simp [hS,mul_comm]
    have hc : (univ : Finset (Fin m)).card < Uᶜ.card := by
      rw [card_compl,card_univ,Fintype.card_fin]
      change m < Fintype.card (Fin (m^2)) - U.card
      rw [Fintype.card_fin]
      omega
    obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
      (f := x.val) (fun _ _ ↦ mem_univ _)
    have hd : Disjoint (ends (i,j)) U := by
      simp [ends,mem_compl.mp hi,mem_compl.mp hj]
    have hk (p) (h : p ∈ S) : Disjoint (ends (i,j)) (ends p) :=
      hd.mono_right (fun _ he ↦ mem_union_right _ (mem_biUnion.mpr ⟨p,h,he⟩))
    have hnot : (i,j) ∉ S := by
      have hi' : i ∈ ends (i,j) := by simp [ends]
      exact fun h ↦ disjoint_left.mp (hk _ h) hi' hi'
    refine ⟨insert (i,j) S,by rw [card_insert_of_notMem hnot,hS],?_,?_⟩
    · intro p h
      rcases mem_insert.mp h with rfl | h
      · exact ⟨hij,he,hd.mono_right subset_union_left⟩
      exact hs _ h
    · intro p h q h' hne
      rcases mem_insert.mp h with rfl | h <;> rcases mem_insert.mp h' with rfl | h'
      · exact (hne rfl).elim
      · exact hk _ h'
      · exact (hk _ h).symm
      exact hp h h' hne

theorem move_four {a b c d : Symbol m} (h : [a,b,c,d].Nodup)
    {p q : Pair m} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hpq : Disjoint (ends p) (ends q))
    (hp' : Disjoint (ends p) {a,b,c,d}) (hq' : Disjoint (ends q) {a,b,c,d}) :
    ∃ σ : Perm (Symbol m), σ a = p.1 ∧ σ b = p.2 ∧ σ c = q.1 ∧ σ d = q.2 ∧
      ∀ i, i ∉ ({a,b,c,d} : Finset _) → i ∉ ends p → i ∉ ends q → σ i = i := by
  refine ⟨swap a p.1 * swap b p.2 * swap c q.1 * swap d q.2,?_⟩
  simp only [ends,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
    List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,Perm.mul_apply,
    swap_apply_def] at *
  grind

end
end
end Sudoku.SymbolAction
