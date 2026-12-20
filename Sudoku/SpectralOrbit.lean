module

public import Sudoku.CoverSpan
public import Sudoku.SparseOrbit

/-! # Embedding the significant spectrum into sparse unitary orbits -/

namespace Sudoku.Compression
@[expose] public section
open Finset Equiv SymbolAction Matrix Filter Real Network.Letters Module.End
open scoped Classical
noncomputable section
variable {m r s : ℕ} {ε C : ℝ}

def extend (v : X m → ℝ) (x : Word m) : ℂ :=
  if h : Balanced x then v ⟨x,h⟩ else 0

theorem extend_move (σ : Perm (Symbol m)) (v : X m → ℝ) (x : Word m) :
    extend (move σ *ᵥ v) x = extend v (x ∘ σ) := by
  rw [move_apply]
  by_cases hx : Balanced x
  · have he : Balanced (x ∘ σ) := (act σ ⟨x,hx⟩).property
    rw [extend,extend,dite_eq_left hx,dite_eq_left he]
    rfl
  have he : ¬Balanced (x ∘ σ) := by
    intro h
    have hk : Balanced ((x ∘ σ) ∘ σ.symm) := (act σ.symm ⟨_,h⟩).property
    exact hx (by simpa [Function.comp_assoc] using hk)
  simp [extend,hx,he]

theorem orbit_permute (σ : Perm (Symbol m)) {v : Word m → ℂ} (h : v ∈ orbit m r s) :
    (fun x : Word m ↦ v (x ∘ σ)) ∈ orbit m r s := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨U,hu,y,hy,rfl⟩ := hv
    apply Submodule.subset_span
    refine ⟨U,hu,y ∘ σ.symm,?_,?_⟩
    · unfold Sparse at *
      exact le_trans (le_of_eq (card_bijective σ.symm σ.symm.bijective
        (fun i ↦ by simp))) hy
    funext x
    exact Fintype.prod_equiv σ _ _ fun i ↦ by simp
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a _ _ hx => exact Submodule.smul_mem _ a hx

theorem block_labels {B : Finset (Positions m)} {R : Positions m}
    (h : Cover univ (m*m.sqrt) B R) (hb : B.card ≤ r) :
    ∃ l : Symbol m → Label m r, slots l = R ∧
      ∀ i j, l i = l j → i = j ∨ ∃ T ∈ B, i ∈ T ∧ j ∈ T := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Fin r) by simpa)
  have he (i) (hi : i ∉ R) : ∃ T : B, i ∈ T.val := by
    have hu : i ∈ B.biUnion id := by simpa [h.rest] using hi
    obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hu
    exact ⟨⟨T,hT⟩,ht⟩
  let l := fun i ↦ if hi : i ∈ R then Sum.inr i else Sum.inl (e (he i hi).choose)
  refine ⟨l,?_,?_⟩
  · ext i
    by_cases hi : i ∈ R <;> simp [slots,l,hi]
  intro i j hij
  by_cases hi : i ∈ R <;> by_cases hj : j ∈ R <;> simp [l,hi,hj] at hij
  · exact Or.inl hij
  have ht := (he j hj).choose_spec
  rw [← hij] at ht
  exact Or.inr ⟨_,(he i hi).choose.property,(he i hi).choose_spec,ht⟩

theorem covered_orbit (hm : 4*m.sqrt ≤ m) {v : X m → ℝ} (hv : Covered ε v) :
    extend v ∈ orbit m (4*m.sqrt) ⌊ε * (m:ℝ)^2⌋₊ := by
  obtain ⟨B,R,hB,hb,hr,hv⟩ := hv
  obtain ⟨l,hl,he⟩ := block_labels hB hb
  apply orbit_mem hm (l := l) (by rw [hl]; exact Nat.le_floor hr.le)
  intro i j hij x
  rw [← extend_move]
  rcases he i j hij with rfl | ⟨T,ht,hi,hj⟩
  · rw [show swap i i = (1 : Perm (Symbol m)) from swap_self _,move_one,one_mulVec]
  rw [hv T ht i hi j hj]

theorem spectral_orbit (hc : 0 < C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : ℝ), exp (-C * (m:ℝ)^2) ≤ a →
      ∀ v : X m → ℝ, (transition m)^4 *ᵥ v = a • v →
        extend v ∈ orbit m (4*m.sqrt) ⌊ε * (m:ℝ)^2⌋₊ := by
  filter_upwards [cover_span hc hε,eventually_ge_atTop 16] with m he hm a ha v hv
  have hs : 4*m.sqrt ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.le_sqrt.mpr hm : 4 ≤ m.sqrt)).trans (Nat.sqrt_le m)
  have hv' : v ∈ generated ε (eigenspace (toLin' ((transition m)^4)) a) := by
    rw [he a ha]
    exact mem_eigenspace_iff.mpr hv
  clear hv
  induction hv' using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨w,_,hw,σ,rfl⟩ := hx
    simp_rw [show extend (move σ *ᵥ w) = _ from funext (extend_move σ w)]
    exact orbit_permute σ (covered_orbit hs hw)
  | zero =>
    rw [show extend (0 : X m → ℝ) = 0 by ext; simp [extend]]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have he : extend (x+y) = extend x + extend y := by
      funext z
      by_cases hz : Balanced z <;> simp [extend,hz]
    rw [he]
    exact Submodule.add_mem _ hx hy
  | smul b x _ hx =>
    have he : extend (b • x) = (b:ℂ) • extend x := by
      funext z
      by_cases hz : Balanced z <;> simp [extend,hz]
    rw [he]
    exact Submodule.smul_mem _ _ hx

end
end
end Sudoku.Compression
