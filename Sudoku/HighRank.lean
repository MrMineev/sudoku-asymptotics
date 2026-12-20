module

public import Sudoku.HighDifferences

/-! # Exponential multiplicity at high symbol degree -/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Module Module.End Finset Equiv
open scoped Classical
noncomputable section
variable {m t k n : ℕ} {V : Submodule ℝ (X m → ℝ)} {f : X m → ℝ}

theorem movable_rank (hv : Stable V) (hf : f ∈ V) (hn : f ≠ 0)
    {D : Positions m} (hd : Movable D k f) (hm : D.card + 2*n + m ≤ m^2) :
    n.choose k ≤ finrank ℝ V := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  obtain ⟨S,hS,hs,hp⟩ := matching z D n hm
  let J := ↥(powersetCard k S)
  have sub (j : J) : j.val ⊆ S := (mem_powersetCard.mp j.property).1
  have size (j : J) : j.val.card = k := (mem_powersetCard.mp j.property).2
  choose σ hzero hfix using fun j : J ↦ hd j.val (size j)
    (fun p h ↦ ⟨(hs p (sub j h)).1,(hs p (sub j h)).2.2⟩)
    (fun _ h _ h' ↦ hp (sub j h) (sub j h'))
  let g (j : J) : V := ⟨f ∘ act (σ j),hv f hf _⟩
  let w (j : J) := (act (σ j)).symm z
  have hdiag (j : J) : (g j).val (w j) ≠ 0 := by
    simpa only [g,w,Function.comp_apply,apply_symm_apply] using (show f z ≠ 0 from hz)
  have hoff (i j : J) (hij : i ≠ j) : (g i).val (w j) = 0 := by
    have hnsub : ¬ i.val ⊆ j.val := fun h ↦ hij
      (Subtype.ext (eq_of_subset_of_card_le h (by rw [size,size])))
    obtain ⟨r,hr,hr'⟩ := not_subset.mp hnsub
    have hrS := sub i hr
    have fix (a) (ha : a ∈ ends r) : (w j).val a = z.val a := by
      have he := hfix j a (disjoint_left.mp (hs r hrS).2.2 ha) (fun p hp' ↦
        disjoint_left.mp (hp hrS (sub j hp') (ne_of_mem_of_not_mem hp' hr').symm) ha)
      change z.val ((σ j).symm a) = z.val a
      rw [show (σ j).symm a = a from (σ j).symm_apply_eq.mpr he.symm]
    apply hzero i r hr
    rw [fix _ (by simp [ends]),fix _ (by simp [ends])]
    exact (hs r hrS).2.1
  rw [← hS,← card_powersetCard,← Fintype.card_coe]
  suffices LinearIndependent ℝ g from this.fintype_card_le_finrank
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (fun v : V ↦ v.val (w i)) hc
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,
    smul_eq_mul,Submodule.coe_zero,Pi.zero_apply] at he
  rw [sum_eq_single i (fun j _ h ↦ by rw [hoff j i h,mul_zero]) (by simp)] at he
  exact (mul_eq_zero.mp he).resolve_right (hdiag i)

theorem high_rank (hv : Stable V) (hf : f ∈ V) (hn : f ≠ 0)
    (hz : frame m t *ᵥ f = 0) (ht : t ≤ m^2)
    (hk : 2*k ≤ t+1) (hm : 2*k + 2*n + m ≤ m^2) :
    n.choose k ≤ finrank ℝ V := by
  obtain ⟨D,hD,g,hg,hg',_,hd⟩ := high_differences hv hf hn hz ht k hk
  exact movable_rank hv hg hg' hd (by omega)

theorem central_lower (k : ℕ) : 2^k ≤ (2*k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show 2*(k+1) = (2*k+1)+1 by omega,Nat.choose_succ_succ',
      ← Nat.choose_symm (show k+1 ≤ 2*k+1 by omega),show 2*k+1-(k+1) = k by omega]
    have : 2^k ≤ (2*k+1).choose k := ih.trans (Nat.choose_le_choose k (Nat.le_succ (2*k)))
    omega

theorem layer_frame {u : ℕ} (hu : u < t) (ht : t ≤ m^2) (hl : layer m t *ᵥ f = f) :
    frame m u *ᵥ f = 0 := by
  have he : cutoff m u * layer m t = 0 :=
    transpose_nested (layer_symm _ _) (cutoff_symm _ _) transpose_zero (layer_lower hu ht)
  have hzero : cutoff m u *ᵥ f = 0 := by rw [← hl,mulVec_mulVec,he,zero_mulVec]
  rw [frame,sum_mulVec]
  apply sum_eq_zero
  intro S hS
  rw [← project_cutoff (mem_marks.mp hS).le (hu.le.trans ht),← mulVec_mulVec,hzero,mulVec_zero]

theorem layer_rank {A : Kernel m} (ha : Equivariant A)
    {r : ℝ} (he : A *ᵥ f = r • f) (hn : f ≠ 0) (hl : layer m t *ᵥ f = f)
    (ht : t ≤ m^2) (hk : 2*k ≤ t) (hm : 6*k + m ≤ m^2) :
    2^k ≤ finrank ℝ (eigenspace (toLin' A) r) := by
  have hv : Stable (eigenspace (toLin' A) r) := by
    intro g hg σ
    rw [mem_eigenspace_iff,toLin'_apply] at hg ⊢
    rw [ha.transport,hg]
    rfl
  have hf : f ∈ eigenspace (toLin' A) r := mem_eigenspace_iff.mpr he
  rcases k.eq_zero_or_pos with rfl | hk'
  · rw [pow_zero]
    exact finrank_pos_iff.mpr ⟨⟨f,hf⟩,0,fun h ↦ hn (congrArg Subtype.val h)⟩
  exact (central_lower k).trans (high_rank hv hf hn
    (layer_frame (u := t-1) (by omega) ht hl) (by omega) (by omega) (by omega))

end
end
end Sudoku.SymbolAction
