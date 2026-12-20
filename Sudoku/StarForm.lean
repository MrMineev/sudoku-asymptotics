module

public import Sudoku.StarBound

/-! # A Rayleigh bound on a subspace with no large symmetric block -/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Module Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {V : Submodule ℝ (X m → ℝ)} {D S : Positions m}
  {a : Symbol m} {L : ℝ} {v : X m → ℝ}

structure Resolution (V : Submodule ℝ (X m → ℝ)) where
  vec : Fin (finrank ℝ V) → X m → ℝ
  mem : ∀ i, vec i ∈ V
  unit : ∀ i, vec i ⬝ᵥ vec i = 1
  orthogonal : ∀ i j, i ≠ j → vec i ⬝ᵥ vec j = 0
  pair : ∀ x ∈ V, ∀ y ∈ V, x ⬝ᵥ y = ∑ i, (x ⬝ᵥ vec i) * (y ⬝ᵥ vec i)

theorem resolution {A : Kernel m} (hs : Aᵀ = A) (hm : ∀ x ∈ V, A *ᵥ x ∈ V) :
    ∃ b : Resolution V, ∀ i, ∃ r : ℝ, A *ᵥ b.vec i = r • b.vec i := by
  let e := WithLp.linearEquiv 2 ℝ (X m → ℝ)
  let W : Submodule ℝ (EuclideanSpace ℝ (X m)) := V.comap e.toLinearMap
  have hd : finrank ℝ W = finrank ℝ V :=
    (e.ofSubmodules W V (Submodule.map_comap_eq_of_surjective e.surjective V)).finrank_eq
  let T := (e.symm.toLinearMap.comp ((toLin' A).comp e.toLinearMap)).restrict
    (p := W) (q := W) (fun x hx ↦ hm x.ofLp hx)
  have hT : T.IsSymmetric := by
    intro x y
    simp only [Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    change y.val.ofLp ⬝ᵥ (A *ᵥ x.val.ofLp) = (A *ᵥ y.val.ofLp) ⬝ᵥ x.val.ofLp
    rw [dotProduct_mulVec,← mulVec_transpose,hs]
  let b := hT.eigenvectorBasis hd
  refine ⟨⟨fun i ↦ (b i).val.ofLp,fun i ↦ (b i).property,?_,?_,?_⟩,?_⟩
  · intro i
    simpa only [Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
      ite_true] using b.inner_eq_ite i i
  · intro i j h
    simpa only [Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
      ite_eq_right (Ne.symm h)] using b.inner_eq_ite j i
  · intro x hx y hy
    have h := b.sum_inner_mul_inner ⟨WithLp.toLp 2 y,hy⟩ ⟨WithLp.toLp 2 x,hx⟩
    simp only [Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at h
    rw [← h]
    exact sum_congr rfl fun i _ ↦ by rw [dotProduct_comm _ y,mul_comm]
  · intro i
    exact ⟨_,congrArg (fun z : W ↦ z.val.ofLp) (hT.apply_eigenvectorBasis hd i)⟩

def Short (D : Positions m) (V : Submodule ℝ (X m → ℝ)) (L : ℝ) : Prop :=
  ∀ T ⊆ D, ∀ w ∈ V, w ≠ 0 → SymmetricBlock T w → (T.card : ℝ) ≤ L

theorem spokes_form (hV : InvariantOn D V) (hl : Short D V L) (hs : S ⊆ D)
    (ha : a ∈ D) (hn : a ∉ S) (hv : v ∈ V) :
    v ⬝ᵥ (spokes a S *ᵥ v) ≤ L * (v ⬝ᵥ v) := by
  obtain ⟨b,hb⟩ := resolution (spokes_symm a S) (V := V)
    (fun _ ↦ hV.spokes_mem ha hs)
  rw [b.pair v hv _ (hV.spokes_mem ha hs hv),b.pair v hv v hv,mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨r,hr⟩ := hb i
  have hne : b.vec i ≠ 0 := by
    intro he
    simpa [he] using b.unit i
  obtain ⟨T,hT,ht,w,hw,hne',hb'⟩ := large_star hV hs ha hn (b.mem i) hne hr
  have hle : r ≤ L := by linarith [hl T hT w hw hne' hb']
  rw [← vecMul_transpose,spokes_symm,← dotProduct_mulVec,hr,
    dotProduct_smul,smul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_right hle (mul_self_nonneg _)

end
end
end Sudoku.SymbolAction
