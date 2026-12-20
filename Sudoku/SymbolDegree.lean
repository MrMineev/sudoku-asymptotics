module

public import Sudoku.PositionFrame

/-! # Orthogonal degree increments and the marked-position inequality -/

namespace Sudoku.SymbolAction
@[expose] public section
open Finset Matrix
open scoped Classical
noncomputable section
variable {m t u : ℕ}

theorem transpose_nested {A B C : Kernel m} (ha : Aᵀ = A) (hb : Bᵀ = B)
    (hc : Cᵀ = C) (h : A * B = C) : B * A = C := by
  simpa only [transpose_mul,ha,hb,hc] using congrArg Matrix.transpose h

theorem project_cutoff {S : Positions m} (hs : S.card ≤ t) (ht : t ≤ m^2) :
    project S * cutoff m t = project S := by
  obtain ⟨T,hST,_,hT⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (by simpa [Symbol] using ht)
  have h₁ := transpose_nested (project_symm T) (project_symm S) (project_symm S)
    (project_nested hST)
  apply eigen_ext (frame_symm m t)
  intro i
  have he := (frame_symm m t).mulVec_eigenvectorBasis i
  rw [← mulVec_mulVec,cutoff,spectralMap_eigen _ _ he]
  split
  · rename_i hz
    rw [hz,zero_smul] at he
    have hp := frame_zero he (mem_marks.mpr hT)
    rw [zero_smul,mulVec_zero]
    conv_rhs => lhs; rw [← h₁]
    rw [← mulVec_mulVec,hp,mulVec_zero]
  rw [one_smul]

theorem cutoff_nested (htu : t ≤ u) (hu : u ≤ m^2) :
    cutoff m u * cutoff m t = cutoff m t := by
  have hf : cutoff m u * frame m t = frame m t := by
    rw [frame,Finset.mul_sum]
    exact sum_congr rfl fun S hS ↦ transpose_nested (project_symm S) (cutoff_symm m u) (project_symm S)
      (project_cutoff ((mem_marks.mp hS).le.trans htu) hu)
  apply eigen_ext (frame_symm m t)
  intro i
  have he := (frame_symm m t).mulVec_eigenvectorBasis i
  rw [← mulVec_mulVec]
  unfold cutoff
  rw [spectralMap_eigen _ _ he]
  split
  · rw [zero_smul,mulVec_zero]
  rename_i hne
  rw [one_smul]
  have he' := congrArg (fun M : Kernel m ↦ M *ᵥ ((frame_symm m t).eigenvectorBasis i).ofLp) hf
  dsimp only at he'
  rw [← mulVec_mulVec,he,mulVec_smul] at he'
  exact smul_right_injective _ hne he'

theorem cutoff_top (m : ℕ) : cutoff m (m^2) = 1 := by
  have hp : project (univ : Positions m) = 1 := by
    apply mulVec_injective
    funext v x
    rw [project_apply,one_mulVec,← expect_const (fixing_nonempty univ) (v x)]
    apply expect_congr rfl
    intro σ hσ
    rw [show σ = 1 from Equiv.Perm.ext (fun i ↦ mem_fixing.mp hσ i (mem_univ _))]
    rfl
  simpa only [hp,one_mul] using project_cutoff (S := (univ : Positions m))
    (t := m^2) (by simp [Symbol]) le_rfl

def layer (m : ℕ) : ℕ → Kernel m
  | 0 => cutoff m 0
  | t+1 => cutoff m (t+1) - cutoff m t

theorem layer_symm (m t : ℕ) : (layer m t)ᵀ = layer m t := by
  cases t <;> simp [layer,transpose_sub,cutoff_symm]

theorem cutoff_layer (ht : t ≤ m^2) : cutoff m t * layer m t = layer m t := by
  cases t with
  | zero => exact cutoff_idem _ _
  | succ t => rw [layer,Matrix.mul_sub,cutoff_idem,cutoff_nested (Nat.le_succ t) ht]

theorem layer_lower (hu : u < t) (ht : t ≤ m^2) :
    layer m t * cutoff m u = 0 := by
  cases t with
  | zero => omega
  | succ t =>
    rw [layer,Matrix.sub_mul,cutoff_nested hu.le ht,cutoff_nested (Nat.le_of_lt_succ hu)
      (Nat.le_of_succ_le ht),sub_self]

theorem layer_idem (ht : t ≤ m^2) : layer m t * layer m t = layer m t := by
  cases t with
  | zero => exact cutoff_idem _ _
  | succ t =>
    conv_lhs => rhs; rw [layer]
    rw [Matrix.mul_sub,layer_lower (Nat.lt_succ_self t) ht,sub_zero]
    exact transpose_nested (cutoff_symm _ _) (layer_symm _ _) (layer_symm _ _) (cutoff_layer ht)

theorem layer_sum (m : ℕ) : ∑ t ∈ range (m^2+1), layer m t = 1 := by
  rw [sum_range_succ']
  simp only [layer,sum_range_sub,sub_add_cancel,cutoff_top]

def marked (S : Positions m) := project S * layer m S.card

theorem marked_bound (v : X m → ℝ) :
    v ⬝ᵥ v ≤ ∑ S : Positions m, (marked S *ᵥ v) ⬝ᵥ (marked S *ᵥ v) := by
  have hu : (univ : Finset (Positions m)) = (univ : Positions m).powerset := by ext; simp
  rw [hu,sum_powerset,card_univ,show Fintype.card (Symbol m) = m^2 from Fintype.card_fin _]
  conv_lhs => rhs; rw [← one_mulVec v,← layer_sum m,sum_mulVec]
  rw [dotProduct_sum]
  apply sum_le_sum
  intro i hi
  have ht := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : v ⬝ᵥ (layer m i *ᵥ v) = (layer m i *ᵥ v) ⬝ᵥ (layer m i *ᵥ v) := by
    conv_rhs => lhs; rw [← layer_symm m i,mulVec_transpose]
    rw [← dotProduct_mulVec,mulVec_mulVec,layer_idem ht]
  have hb := cutoff_frame (layer m i *ᵥ v) i
  rw [mulVec_mulVec,cutoff_layer ht] at hb
  apply he.le.trans (hb.trans _)
  exact le_of_eq (sum_congr rfl fun S hs ↦ by
    rw [marked,(mem_marks.mp hs),mulVec_mulVec])

end
end
end Sudoku.SymbolAction
