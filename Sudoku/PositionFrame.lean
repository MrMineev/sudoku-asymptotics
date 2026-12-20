module

public import Sudoku.PositionAverage

/-! # The frame of all sets of `t` marked positions

The frame operator commutes with each summand. Project any eigenvector
of nonzero eigenvalue to a nonzero summand. Its Rayleigh quotient there
is at least one, since that summand now acts as the identity.
-/

namespace Sudoku.SymbolAction
@[expose] public section
open Finset Matrix Equiv
open scoped Classical
noncomputable section
variable {m t : ℕ}

def marks (m t : ℕ) : Finset (Positions m) := powersetCard t univ

@[simp] theorem mem_marks {S : Positions m} : S ∈ marks m t ↔ S.card = t := by
  simp [marks]

def frame (m t : ℕ) : Kernel m := ∑ S ∈ marks m t, project S

theorem frame_symm (m t : ℕ) : (frame m t).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,frame,transpose_sum]
  simp only [project_symm]

theorem frame_equivariant (m t : ℕ) : Equivariant (frame m t) := by
  intro σ x y
  rw [frame,Matrix.sum_apply,Matrix.sum_apply]
  exact sum_equiv σ.finsetCongr (by simp) fun S _ ↦ project_covariant S σ x y

theorem norm_nonneg (v : X m → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem frame_form (v : X m → ℝ) (t : ℕ) : v ⬝ᵥ (frame m t *ᵥ v) =
    ∑ S ∈ marks m t, (project S *ᵥ v) ⬝ᵥ (project S *ᵥ v) := by
  rw [frame,sum_mulVec,dotProduct_sum]
  apply sum_congr rfl
  intro S _
  conv_rhs =>
    lhs
    rw [← project_symm S,mulVec_transpose]
  rw [← dotProduct_mulVec,mulVec_mulVec,project_nested (Subset.refl S)]

theorem frame_zero {v : X m → ℝ} (hv : frame m t *ᵥ v = 0)
    {S : Positions m} (hs : S ∈ marks m t) : project S *ᵥ v = 0 := by
  apply dotProduct_self_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply (single_le_sum (f := fun T ↦ (project T *ᵥ v) ⬝ᵥ (project T *ᵥ v))
    (fun _ _ ↦ norm_nonneg _) hs).trans
  rw [← frame_form,hv,dotProduct_zero]

theorem frame_gap {v : X m → ℝ} {r : ℝ} (hv : v ≠ 0) (hr : r ≠ 0)
    (he : frame m t *ᵥ v = r • v) : 1 ≤ r := by
  have hn : frame m t *ᵥ v ≠ 0 := he.symm ▸ smul_ne_zero hr hv
  rw [frame,sum_mulVec] at hn
  obtain ⟨S,hs,hS⟩ := exists_ne_zero_of_sum_ne_zero hn
  let w := project S *ᵥ v
  have hw : frame m t *ᵥ w = r • w := by
    unfold w
    rw [mulVec_mulVec,← (frame_equivariant m t).comm S,← mulVec_mulVec,he,mulVec_smul]
  have hp : 0 < w ⬝ᵥ w := lt_of_le_of_ne (norm_nonneg w)
    (Ne.symm (fun h ↦ hS (dotProduct_self_eq_zero.mp h)))
  have hs' : project S *ᵥ w = w := by
    unfold w
    rw [mulVec_mulVec,project_nested (Subset.refl S)]
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul,← smul_eq_mul,← dotProduct_smul,← hw,frame_form]
  simpa only [hs'] using single_le_sum
    (f := fun T ↦ (project T *ᵥ w) ⬝ᵥ (project T *ᵥ w)) (fun _ _ ↦ norm_nonneg _) hs

def cutoff (m t : ℕ) := spectralMap (frame_symm m t) (fun r ↦ if r = 0 then 0 else 1)

theorem cutoff_symm (m t : ℕ) : (cutoff m t)ᵀ = cutoff m t := by
  ext x y
  rw [transpose_apply,cutoff,spectralMap_symm]

theorem cutoff_idem (m t : ℕ) : cutoff m t * cutoff m t = cutoff m t := by
  rw [cutoff,spectralMap_mul]
  apply congrArg (spectralMap _)
  funext r
  split <;> simp

theorem cutoff_frame (v : X m → ℝ) (t : ℕ) :
    (cutoff m t *ᵥ v) ⬝ᵥ (cutoff m t *ᵥ v) ≤
      ∑ S ∈ marks m t, (project S *ᵥ v) ⬝ᵥ (project S *ᵥ v) := by
  conv_lhs =>
    lhs
    rw [← cutoff_symm m t,mulVec_transpose]
  rw [← dotProduct_mulVec,mulVec_mulVec,cutoff_idem,← frame_form]
  let h := frame_symm m t
  rw [spectral_pairing h]
  have hu : v ⬝ᵥ (cutoff m t *ᵥ v) = ∑ i, (if h.eigenvalues i = 0 then 0 else 1) *
      ((v ⬝ᵥ (h.eigenvectorBasis i).ofLp) * (v ⬝ᵥ (h.eigenvectorBasis i).ofLp)) := by
    change (∑ x, v x * (spectralMap h _ *ᵥ v) x) = _
    simp only [spectralMap_apply,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [dotProduct,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hu]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
  split
  · exact le_of_eq (by symm; assumption)
  · rename_i hi
    exact frame_gap (fun hz ↦ h.eigenvectorBasis.orthonormal.ne_zero i
      ((WithLp.ofLp_eq_zero _).mp hz)) hi (h.mulVec_eigenvectorBasis i)

end
end
end Sudoku.SymbolAction
