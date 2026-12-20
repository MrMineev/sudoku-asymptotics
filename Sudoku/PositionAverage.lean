module

public import Sudoku.SpectralEnergy

/-! # Projection onto observables of a specified set of symbol positions -/

namespace Sudoku.SymbolAction
@[expose] public section
open Finset Matrix Equiv
open scoped BigOperators Classical
noncomputable section
variable {m : ℕ}

abbrev Kernel (m : ℕ) := Matrix (X m) (X m) ℝ
abbrev Positions (m : ℕ) := Finset (Symbol m)

def Equivariant (A : Kernel m) : Prop := ∀ σ x y, A (act σ x) (act σ y) = A x y

def fixing (S : Positions m) := univ.filter fun σ : Perm (Symbol m) ↦ ∀ i ∈ S, σ i = i

theorem mem_fixing {σ : Perm (Symbol m)} {S : Positions m} :
    σ ∈ fixing S ↔ ∀ i ∈ S, σ i = i := by simp [fixing]

theorem fixing_nonempty (S : Positions m) : (fixing S).Nonempty :=
  ⟨1,mem_fixing.mpr fun _ _ ↦ rfl⟩

def project (S : Positions m) : Kernel m :=
  .of fun x y ↦ 𝔼 σ ∈ fixing S, if act σ x = y then 1 else 0

theorem project_apply (S : Positions m) (v : X m → ℝ) (x : X m) :
    (project S *ᵥ v) x = 𝔼 σ ∈ fixing S, v (act σ x) := by
  simp only [mulVec,dotProduct,project,of_apply,expect_mul]
  rw [← expect_sum_comm]
  simp

theorem project_symm (S : Positions m) : (project S)ᵀ = project S := by
  ext x y
  apply expect_equiv (Equiv.inv _)
  · intro σ
    simp only [Equiv.inv_apply,mem_fixing,Perm.inv_def]
    exact forall_congr' fun i ↦ forall_congr' fun _ ↦
      (show σ i = i ↔ σ.symm i = i from eq_comm.trans σ.symm_apply_eq.symm)
  intro σ _
  have he : act σ y = x ↔ act σ⁻¹ x = y := (act σ).eq_symm_apply.symm.trans eq_comm
  simp only [Equiv.inv_apply,he]

theorem fixed_project (S : Positions m) {σ : Perm (Symbol m)} (h : σ ∈ fixing S)
    (v : X m → ℝ) (x : X m) : (project S *ᵥ v) (act σ x) = (project S *ᵥ v) x := by
  rw [project_apply,project_apply]
  apply expect_equiv (Equiv.mulLeft σ)
  · intro τ
    change τ ∈ fixing S ↔ σ * τ ∈ fixing S
    simp only [mem_fixing,Perm.mul_apply]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    exact (σ.injective.eq_iff).symm.trans (by rw [mem_fixing.mp h i hi])
  exact fun _ _ ↦ rfl

theorem fixing_transitive (S : Positions m) {x y : X m} (he : ∀ i ∈ S, x.val i = y.val i) :
    ∃ σ ∈ fixing S, act σ x = y := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨σ,hσ⟩ := relabel_transitive x y
    exact ⟨σ,by simp [mem_fixing],hσ⟩
  | @insert i S hi ih =>
    obtain ⟨σ,hσ,hy⟩ := ih fun j hj ↦ he j (mem_insert_of_mem hj)
    refine ⟨swap i (σ i) * σ,mem_fixing.mpr ?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      have hj' : j ≠ i := by rintro rfl; contradiction
      have hf := mem_fixing.mp hσ j hj
      have hn : j ≠ σ i := fun h ↦ hj' (σ.injective (hf.trans h))
      rw [Perm.mul_apply,hf,swap_apply_of_ne_of_ne hj' hn]
    · have hh : x.val (σ i) = x.val i := (congrArg (fun w : X m ↦ w.val i) hy).trans
        (he i (mem_insert_self _ _)).symm
      rw [← hy]
      apply Subtype.ext
      funext j
      change x.val (swap i (σ i) (σ j)) = x.val (σ j)
      rw [swap_apply_def]
      split_ifs <;> grind

theorem project_local (S : Positions m) (v : X m → ℝ) {x y : X m}
    (he : ∀ i ∈ S, x.val i = y.val i) : (project S *ᵥ v) x = (project S *ᵥ v) y := by
  obtain ⟨σ,hσ,rfl⟩ := fixing_transitive S he
  exact (fixed_project S hσ _ _).symm

theorem project_fixed (S : Positions m) (v : X m → ℝ)
    (hv : ∀ x y : X m, (∀ i ∈ S, x.val i = y.val i) → v x = v y) :
    project S *ᵥ v = v := by
  funext x
  rw [project_apply,← expect_const (fixing_nonempty S) (v x)]
  exact expect_congr rfl fun σ hσ ↦ hv _ _ fun i hi ↦ congrArg x.val (mem_fixing.mp hσ i hi)

theorem project_nested {S T : Positions m} (h : S ⊆ T) :
    project T * project S = project S := by
  apply mulVec_injective
  funext v x
  rw [← mulVec_mulVec,project_apply,← expect_const (fixing_nonempty T) ((project S *ᵥ v) x)]
  exact expect_congr rfl fun σ hσ ↦ fixed_project S
    (mem_fixing.mpr fun i hi ↦ mem_fixing.mp hσ i (h hi)) _ _

theorem project_covariant (S : Positions m) (σ : Perm (Symbol m)) (x y : X m) :
    project S (act σ x) (act σ y) = project (σ.finsetCongr S) x y := by
  apply expect_equiv (MulAut.conj σ).toEquiv
  · intro τ
    change τ ∈ fixing S ↔ (MulAut.conj σ) τ ∈ fixing (σ.finsetCongr S)
    simp only [mem_fixing,MulAut.conj_apply,Perm.mul_apply,Perm.inv_def,
      finsetCongr_apply,mem_map_equiv]
    constructor
    · intro h i hi
      rw [h _ hi,σ.apply_symm_apply]
    intro h i hi
    have he := h (σ i) (by simpa using hi)
    simpa using he
  intro τ _
  have he : act τ (act σ x) = act σ y ↔ act ((MulAut.conj σ) τ) x = y := by
    rw [← (act σ).injective.eq_iff (a := act ((MulAut.conj σ) τ) x) (b := y),
      ← act_mul ((MulAut.conj σ) τ),MulAut.conj_apply,mul_assoc (σ*τ),inv_mul_cancel,
      mul_one,act_mul]
  exact if_congr he rfl rfl

theorem Equivariant.comm {A : Kernel m} (h : Equivariant A) (S : Positions m) :
    project S * A = A * project S := by
  apply mulVec_injective
  funext v x
  rw [← mulVec_mulVec,← mulVec_mulVec,project_apply]
  change _ = ∑ y, A x y * (project S *ᵥ v) y
  simp only [project_apply,mul_expect]
  rw [← expect_sum_comm]
  exact expect_congr rfl fun σ _ ↦ (Fintype.sum_equiv (act σ) _ _
    (fun y ↦ congrArg (· * _) (h σ x y).symm)).symm

end
end
end Sudoku.SymbolAction
