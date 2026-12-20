module

public import Sudoku.SymbolFlat

/-! # Spectral multipliers preserving the symmetries of a word kernel -/

namespace Sudoku
@[expose] public section
open Matrix Finset SymbolAction
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ}

def spectralMap (h : A.IsHermitian) (f : ℝ → ℝ) : Matrix J J ℝ :=
  .of fun x y ↦ ∑ i, f (h.eigenvalues i) *
    (h.eigenvectorBasis i x * h.eigenvectorBasis i y)

theorem spectralMap_symm (h : A.IsHermitian) (f : ℝ → ℝ) (x y : J) :
    spectralMap h f x y = spectralMap h f y x := by
  simp only [spectralMap,of_apply,mul_comm (h.eigenvectorBasis _ x)]

theorem spectralMap_apply (h : A.IsHermitian) (f : ℝ → ℝ) (v : J → ℝ) (x : J) :
    (spectralMap h f *ᵥ v) x = ∑ i, f (h.eigenvalues i) *
      (h.eigenvectorBasis i x * (v ⬝ᵥ (h.eigenvectorBasis i).ofLp)) := by
  simp only [mulVec,dotProduct,spectralMap,of_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem resolve (h : A.IsHermitian) (v : J → ℝ) (x : J) :
    v x = ∑ i, h.eigenvectorBasis i x * (v ⬝ᵥ (h.eigenvectorBasis i).ofLp) := by
  have he := h.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 (Pi.single x 1))
    (WithLp.toLp 2 v)
  simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,WithLp.ofLp_toLp,
    dotProduct_single,mul_one] using he.symm

theorem spectralMap_eigen (h : A.IsHermitian) (f : ℝ → ℝ) {v : J → ℝ} {r : ℝ}
    (he : A *ᵥ v = r • v) : spectralMap h f *ᵥ v = f r • v := by
  have hs : Aᵀ = A := (conjTranspose_eq_transpose_of_trivial A).symm.trans h.eq
  funext x
  rw [spectralMap_apply,Pi.smul_apply,smul_eq_mul,resolve h v x,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : h.eigenvalues i = r
  · rw [hi]
  have hz : v ⬝ᵥ (h.eigenvectorBasis i).ofLp = 0 := by
    apply (mul_eq_zero.mp (show (h.eigenvalues i - r) *
      (v ⬝ᵥ (h.eigenvectorBasis i).ofLp) = 0 from ?_)).resolve_left (sub_ne_zero.mpr hi)
    rw [sub_mul,sub_eq_zero,← smul_eq_mul,← dotProduct_smul,← h.mulVec_eigenvectorBasis,
      dotProduct_mulVec,← mulVec_transpose,hs,he,smul_dotProduct,smul_eq_mul]
  rw [hz,mul_zero,mul_zero,mul_zero]

theorem eigen_ext (h : A.IsHermitian) {B C : Matrix J J ℝ}
    (he : ∀ i, B *ᵥ (h.eigenvectorBasis i).ofLp = C *ᵥ (h.eigenvectorBasis i).ofLp) :
    B = C := by
  apply mulVec_injective
  funext v
  have hv : v = ∑ i, (v ⬝ᵥ (h.eigenvectorBasis i).ofLp) • (h.eigenvectorBasis i).ofLp := by
    funext x
    rw [resolve h v x,Finset.sum_apply]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hv,mulVec_sum,mulVec_sum]
  simp only [mulVec_smul,he]

theorem spectralMap_mul (h : A.IsHermitian) (f g : ℝ → ℝ) :
    spectralMap h f * spectralMap h g = spectralMap h (fun r ↦ f r * g r) := by
  apply eigen_ext h
  intro i
  have he := h.mulVec_eigenvectorBasis i
  rw [← mulVec_mulVec,spectralMap_eigen h g he,mulVec_smul,spectralMap_eigen h f he,
    spectralMap_eigen h _ he,smul_smul,mul_comm]

theorem spectralMap_id (h : A.IsHermitian) : spectralMap h id = A := by
  apply eigen_ext h
  intro i
  rw [spectralMap_eigen h id (h.mulVec_eigenvectorBasis i),h.mulVec_eigenvectorBasis]
  rfl

variable {m : ℕ} {B : Matrix (X m) (X m) ℝ}

theorem spectralMap_invariant (h : B.IsHermitian) (hi : Invariant B)
    {f : ℝ → ℝ} (hf : f 0 = 0) : Invariant (spectralMap h f) where
  symbols σ := by
    let p := act σ
    let C := spectralMap h f
    suffices C.submatrix p p = C from fun x y ↦ congrFun (congrFun this x) y
    apply eigen_ext h
    intro i
    let v := (h.eigenvectorBasis i).ofLp
    have he : B *ᵥ (v ∘ p.symm) = h.eigenvalues i • (v ∘ p.symm) :=
      Module.End.mem_eigenspace_iff.mp (hi.stable _ v
        (Module.End.mem_eigenspace_iff.mpr (h.mulVec_eigenvectorBasis i)) σ.symm)
    funext x
    calc
      _ = (C *ᵥ (v ∘ p.symm)) (p x) := Fintype.sum_equiv p _ _ fun y ↦ by
        simp only [submatrix_apply,Function.comp_apply,Equiv.symm_apply_apply,v]
      _ = _ := by
        unfold C
        rw [spectralMap_eigen h f he,spectralMap_eigen h f (h.mulVec_eigenvectorBasis i)]
        simp [v]
  rows y π x := by
    apply sum_congr rfl
    intro i _
    by_cases hz : h.eigenvalues i = 0
    · simp [hz,hf]
    have he : h.eigenvectorBasis i (letters π x) = h.eigenvectorBasis i x := by
      apply mul_left_cancel₀ hz
      change (h.eigenvalues i • (h.eigenvectorBasis i).ofLp) _ =
        (h.eigenvalues i • (h.eigenvectorBasis i).ofLp) _
      rw [← h.mulVec_eigenvectorBasis]
      exact sum_congr rfl fun j _ ↦ congrArg (· * _) (hi.rows j π x)
    rw [he]
  centred x := by
    have he : B *ᵥ (fun _ ↦ (1:ℝ)) = (0:ℝ) • (fun _ ↦ (1:ℝ)) := by
      ext y
      simp [mulVec,dotProduct,hi.centred]
    simpa [mulVec,dotProduct,hf] using congrFun (spectralMap_eigen h f he) x

end
end
end Sudoku
