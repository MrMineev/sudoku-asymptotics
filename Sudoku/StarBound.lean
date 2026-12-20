module

public import Sudoku.StarAction

/-! # A large star eigenvalue forces a symmetric block

At the first set of positions where a large eigenvalue can occur,
each spoke preserves its eigenspace. A negative swap direction would
give an even larger eigenvalue on the smaller set.
-/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section
variable {m : ℕ} {V : Submodule ℝ (X m → ℝ)} {D S : Positions m}
  {a b : Symbol m} {r : ℝ} {v : X m → ℝ}

private theorem spoke_fixed {A B U : Kernel m}
    (hc : B * A = A * B) (hs : U * A = 1 + B * U) (hi : U * U = 1)
    (ha : ∀ w ∈ V, A *ᵥ w ∈ V) (hu : ∀ w ∈ V, U *ᵥ w ∈ V)
    (hl : ∀ w ∈ V, ∀ t : ℝ, r ≤ t → B *ᵥ w = t • w → w = 0)
    (hv : v ∈ V) (he : A *ᵥ v = r • v) : U *ᵥ v = v := by
  have hx (w : X m → ℝ) (hw : A *ᵥ w = r • w) :
      B *ᵥ (U *ᵥ w) = r • (U *ᵥ w) - w := by
    apply eq_sub_of_add_eq'
    conv_lhs => lhs; rw [← one_mulVec w]
    rw [mulVec_mulVec,← add_mulVec,← hs,← mulVec_mulVec,hw,mulVec_smul]
  have h₁ : A *ᵥ (U *ᵥ v) = r • (U *ᵥ v) := by
    apply sub_eq_zero.mp
    apply hl _ (V.sub_mem (ha _ (hu v hv)) (V.smul_mem _ (hu v hv))) _ le_rfl
    rw [mulVec_sub,mulVec_smul,mulVec_mulVec,hc,← mulVec_mulVec,hx v he,
      mulVec_sub,mulVec_smul,he,smul_sub,smul_sub]
    abel
  have h₂ := hx _ h₁
  rw [mulVec_mulVec v U U,hi,one_mulVec] at h₂
  apply sub_eq_zero.mp
  apply hl _ (V.sub_mem (hu v hv) hv) (r+1) (by linarith)
  rw [mulVec_sub,hx v he,h₂,add_smul,one_smul,smul_sub]
  abel

def SymmetricBlock (S : Positions m) (v : X m → ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, move (swap i j) *ᵥ v = v

theorem block_of_spokes (h : ∀ i ∈ S, move (swap a i) *ᵥ v = v) :
    SymmetricBlock (insert a S) v := by
  intro i hi' j hj'
  rcases mem_insert.mp hi' with rfl | hi
  · rcases mem_insert.mp hj' with rfl | hj
    · rw [swap_self,move_apply]; rfl
    exact h j hj
  rcases mem_insert.mp hj' with rfl | hj
  · rw [swap_comm]
    exact h i hi
  by_cases e : i = j
  · rw [e,swap_self,move_apply]; rfl
  by_cases ea : i = a
  · rw [ea,h j hj]
  have hu := mul_swap_eq_swap_mul (swap a i) a j
  by_cases eb : j = a
  · rw [eb,swap_comm,h i hi]
  rw [swap_apply_left,swap_apply_of_ne_of_ne eb (Ne.symm e)] at hu
  calc
    _ = move (swap i j) *ᵥ (move (swap a i) *ᵥ v) := by rw [h i hi]
    _ = v := by rw [mulVec_mulVec,move_mul,← hu,← move_mul,← mulVec_mulVec,h j hj,h i hi]

theorem large_star (hV : InvariantOn D V) (hs : S ⊆ D) (ha : a ∈ D) (hn : a ∉ S)
    (hv : v ∈ V) (hne : v ≠ 0) (he : spokes a S *ᵥ v = r • v) :
    ∃ T ⊆ D, r + 1 ≤ (T.card : ℝ) ∧ ∃ w ∈ V, w ≠ 0 ∧ SymmetricBlock T w := by
  induction S using Finset.strongInductionOn generalizing a v r with
  | _ S ih =>
    by_cases hex : ∃ b ∈ S, ∃ w ∈ V, ∃ t : ℝ, r ≤ t ∧
        spokes b (S.erase b) *ᵥ w = t • w ∧ w ≠ 0
    · obtain ⟨b,hb,w,hw,t,ht,h,hne'⟩ := hex
      obtain ⟨T,hT,ht',hT'⟩ := ih _ (erase_ssubset hb) ((erase_subset _ _).trans hs)
        (hs hb) (notMem_erase _ _) hw hne' h
      exact ⟨T,hT,by linarith,hT'⟩
    push Not at hex
    have hfix (b) (hb : b ∈ S) : move (swap a b) *ᵥ v = v :=
      spoke_fixed (spokes_comm hn hb) (spokes_step hn hb)
        (by rw [move_mul,swap_mul_self,move_one])
        (fun _ ↦ hV.spokes_mem ha hs) (hV a ha b (hs hb)) (hex b hb) hv he
    have hcard : (S.card : ℝ) • v = r • v := by
      rw [← he,spokes,sum_mulVec,sum_congr rfl hfix,sum_const,Nat.cast_smul_eq_nsmul]
    have hval := smul_left_injective ℝ hne hcard
    exact ⟨insert a S,insert_subset ha hs,by rw [card_insert_of_notMem hn,Nat.cast_add,
      Nat.cast_one,hval],v,hv,hne,block_of_spokes hfix⟩

end
end
end Sudoku.SymbolAction
