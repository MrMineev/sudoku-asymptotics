module

public import Sudoku.MarkedEnergy

/-! # Locality and cancellation of individual marked rows -/

namespace Sudoku.SymbolAction
@[expose] public section
open Finset Matrix Equiv
open scoped Classical BigOperators
noncomputable section
variable {m t : ℕ} {S : Positions m}

theorem positions_le (S : Positions m) : S.card ≤ m^2 := by
  simpa [Symbol] using card_le_univ S

theorem layer_annihilates (hs : S.card < t) (ht : t ≤ m^2) {v : X m → ℝ}
    (hv : ∀ σ ∈ fixing S, ∀ x, v (act σ x) = v x) : layer m t *ᵥ v = 0 := by
  have hp : project S *ᵥ v = v := by
    funext x
    rw [project_apply,← expect_const (fixing_nonempty S) (v x)]
    exact expect_congr rfl fun σ hσ ↦ hv σ hσ x
  have hc := transpose_nested (project_symm S) (cutoff_symm m S.card)
    (project_symm S) (project_cutoff le_rfl (positions_le S))
  rw [← hp,← hc,mulVec_mulVec,← Matrix.mul_assoc,layer_lower hs ht,Matrix.zero_mul,zero_mulVec]

theorem commute_cutoff {A : Kernel m} (t : ℕ) (ha : A * frame m t = frame m t * A) :
    A * cutoff m t = cutoff m t * A := by
  apply eigen_ext (frame_symm m t)
  intro i
  have he := (frame_symm m t).mulVec_eigenvectorBasis i
  have he' := congrArg (A *ᵥ ·) he
  rw [mulVec_mulVec,ha,← mulVec_mulVec,mulVec_smul] at he'
  rw [← mulVec_mulVec,← mulVec_mulVec,cutoff,spectralMap_eigen _ _ he,
    spectralMap_eigen _ _ he',mulVec_smul]

theorem commute_layer {A : Kernel m} (ha : ∀ t, A * frame m t = frame m t * A) (t : ℕ) :
    A * layer m t = layer m t * A := by
  cases t <;> simp only [layer,Matrix.mul_sub,Matrix.sub_mul,commute_cutoff _ (ha _)]

theorem marked_symm (S : Positions m) : (marked S)ᵀ = marked S := by
  rw [marked,transpose_mul,project_symm,layer_symm]
  exact (commute_layer (fun t ↦ (frame_equivariant m t).comm S) _).symm

theorem marked_singleton (hs : S.card = 1) {v : X m → ℝ} (hv : Anonymous v) :
    marked S *ᵥ v = 0 := by
  rw [← marked_symm,marked,transpose_mul,project_symm,layer_symm,← mulVec_mulVec]
  apply layer_annihilates (S := ∅) (by simp [hs]) (positions_le S)
  intro σ _ x
  obtain ⟨i,rfl⟩ := card_eq_one.mp hs
  let p := swap ((act σ x).val i) (x.val i)
  calc
    _ = (project {i} *ᵥ v) (letters p (act σ x)) := by
      rw [project_apply,project_apply]
      exact expect_congr rfl fun τ _ ↦ (hv p (act τ (act σ x))).symm
    _ = _ := project_local _ _ (by simp [letters,p])

end
end
end Sudoku.SymbolAction

namespace Sudoku.Network
@[expose] public section
open Finset Matrix SymbolAction Equiv
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ}

def component (S : Positions m) (w : X m) :=
  marked S *ᵥ (fun x ↦ 1 + polar m false w x)

theorem component_singleton {S : Positions m} (hs : S.card = 1) (w : X m) :
    component S w = 0 :=
  marked_singleton hs fun p x ↦ congrArg (1 + ·) ((polar_feature m false).letters w p x)

def rootMatrix (m : ℕ) : Kernel m := .of fun x y ↦ 1 + polar m false x y

theorem root_commutes (S : Positions m) :
    rootMatrix m * marked S = marked S * rootMatrix m := by
  have he : Equivariant (rootMatrix m) := fun σ x y ↦
    congrArg (1 + ·) ((polar_feature m false).symbols σ x y)
  have hf (t : ℕ) : rootMatrix m * frame m t = frame m t * rootMatrix m := by
    rw [frame,Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun T _ ↦ (he.comm T).symm
  rw [marked,← Matrix.mul_assoc,← he.comm,Matrix.mul_assoc,commute_layer hf,Matrix.mul_assoc]

theorem component_symm (S : Positions m) (w x : X m) :
    component S w x = component S x w := by
  have h : (rootMatrix m)ᵀ = rootMatrix m := by
    ext i j
    exact congrArg (1 + ·) (polar_symm false j i)
  have he : (rootMatrix m * marked S)ᵀ = rootMatrix m * marked S := by
    rw [transpose_mul,h,marked_symm,root_commutes]
  have hc (y z : X m) : component S y z = (rootMatrix m * marked S) z y := by
    rw [root_commutes,Matrix.mul_apply]
    exact sum_congr rfl fun j _ ↦ congrArg (_ * ·) (congrArg (1 + ·) (polar_symm false y j))
  rw [hc,hc]
  exact congrArg (fun A : Kernel m ↦ A w x) he

theorem component_local (S : Positions m) {x y : X m} (h : ∀ i ∈ S, x.val i = y.val i) :
    component S x = component S y := by
  funext j
  rw [component_symm,component_symm S y,component,marked,← mulVec_mulVec]
  exact project_local _ _ h

theorem markedEnergy_singleton {p : Mask m} {i : Fin m} (h : (p i).card = 1) :
    markedEnergy p = 0 := by
  have hz (x : Fin m → X m) : rowTensor (selected (fullRoot m) univ p) x = 0 := by
    apply expect_eq_zero
    intro z _
    apply prod_eq_zero (mem_univ i)
    rw [selected,ite_eq_left (mem_univ _)]
    exact congrFun (component_singleton h (z.val i)) (x i)
  simp [markedEnergy,rms_sq,hz]

end
end
end Sudoku.Network
