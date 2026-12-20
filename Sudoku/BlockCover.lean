module

public import Sudoku.BlockRank

/-! # Successively extract large disjoint symmetric blocks -/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Finset Equiv Equiv.Perm Module
open scoped Classical
noncomputable section
variable {m : ℕ} {D T : Positions m} {V : Submodule ℝ (X m → ℝ)} {L : ℕ}

def freeze (V : Submodule ℝ (X m → ℝ)) (T : Positions m) : Submodule ℝ (X m → ℝ) where
  carrier := {v | v ∈ V ∧ SymmetricBlock T v}
  zero_mem' := ⟨V.zero_mem,fun _ _ _ _ ↦ mulVec_zero _⟩
  add_mem' := fun {x y} hx hy ↦ ⟨V.add_mem hx.1 hy.1,fun i hi j hj ↦ by
    rw [mulVec_add,hx.2 i hi j hj,hy.2 i hi j hj]⟩
  smul_mem' := fun r _ hx ↦ ⟨V.smul_mem r hx.1,fun i hi j hj ↦ by
    rw [mulVec_smul,hx.2 i hi j hj]⟩

theorem InvariantOn.freeze (hV : InvariantOn D V) (T : Positions m) :
    InvariantOn (D \ T) (freeze V T) := by
  intro a ha b hb v hv
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  refine ⟨hV a ha b hb _ hv.1,?_⟩
  intro i hi j hj
  have h (k) (hk : k ∈ T) : swap a b k = k :=
    swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk ha') (ne_of_mem_of_not_mem hk hb')
  have he := mul_swap_eq_swap_mul (swap a b) i j
  rw [h i hi,h j hj] at he
  rw [mulVec_mulVec,move_mul,← he,← move_mul,← mulVec_mulVec,hv.2 i hi j hj]

structure Cover (D : Positions m) (L : ℕ) (B : Finset (Positions m)) (R : Positions m) : Prop where
  disjoint : (B : Set (Positions m)).PairwiseDisjoint id
  large : ∀ T ∈ B, L < T.card
  sub : ∀ T ∈ B, T ⊆ D
  rest : R = D \ B.biUnion id

theorem Cover.count {B : Finset (Positions m)} {R : Positions m} (h : Cover D L B R) :
    B.card * L + R.card ≤ D.card := by
  have hs : B.biUnion id ⊆ D := biUnion_subset.mpr h.sub
  have hc : B.card * L ≤ (B.biUnion id).card := by
    rw [card_biUnion h.disjoint,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun T ht ↦ (h.large T ht).le
  rw [h.rest,card_sdiff_of_subset hs]
  have := card_le_card hs
  omega

theorem block_cover (hV : InvariantOn D V) (L : ℕ) {v : X m → ℝ} (hv : v ∈ V) (hn : v ≠ 0) :
    ∃ B R, Cover D L B R ∧
      (R.card.factorial : ℝ) ≤ finrank ℝ V * ((m:ℝ) + L)^R.card ∧
      ∃ w ∈ V, w ≠ 0 ∧ ∀ T ∈ B, SymmetricBlock T w := by
  induction D using Finset.strongInductionOn generalizing V v with
  | _ D ih =>
    by_cases hl : Short D V L
    · exact ⟨∅,D,⟨by simp,by simp,by simp,by simp⟩,
        block_rank hV hl (by positivity) hv hn,v,hv,hn,by simp⟩
    unfold Short at hl
    push Not at hl
    obtain ⟨T,hT,u,hu,hu',ht,hL⟩ := hl
    have hlt : L < T.card := by exact_mod_cast hL
    have hsub : D \ T ⊂ D := by
      obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le L |>.trans_lt hlt)
      exact ⟨sdiff_subset,fun h ↦ (mem_sdiff.mp (h (hT hi))).2 hi⟩
    obtain ⟨B,R,hB,hr,w,hw,hnw,hf⟩ := ih _ hsub (hV.freeze T) (v := u) ⟨hu,ht⟩ hu'
    refine ⟨insert T B,R,⟨?_,?_,?_,?_⟩,?_,w,hw.1,hnw,?_⟩
    · rw [coe_insert]
      have hd (S) (hs : S ∈ B) : Disjoint T S :=
        disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp (hB.sub S hs hj)).2 hi
      intro i hi' j hj' hne
      rcases Set.mem_insert_iff.mp hi' with rfl | hi <;>
        rcases Set.mem_insert_iff.mp hj' with rfl | hj
      · exact False.elim (hne rfl)
      · exact hd j hj
      · exact (hd i hi).symm
      exact hB.disjoint hi hj hne
    · simp only [forall_mem_insert]
      exact ⟨hlt,hB.large⟩
    · simp only [forall_mem_insert]
      exact ⟨hT,fun S hs ↦ (hB.sub S hs).trans sdiff_subset⟩
    · rw [hB.rest,biUnion_insert,id_eq,sdiff_sdiff_left]
    · have hm := Submodule.finrank_mono (show freeze V T ≤ V from fun _ h ↦ h.1)
      exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
    simp only [forall_mem_insert]
    exact ⟨hw.2,hf⟩

end
end
end Sudoku.SymbolAction
