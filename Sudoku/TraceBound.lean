module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Bounding a positive form by the trace divided by eigenvalue multiplicity -/

namespace Sudoku
@[expose] public section
open Matrix Module Module.End Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ}

theorem eigencount (h : A.IsHermitian) (r : ℝ) :
    finrank ℝ (eigenspace (toLin' A) r) ≤ #{i | r = h.eigenvalues i} := by
  have he := LinearMap.finrank_eigenspace_le (toLin' A) r
  rw [charpoly_toLin',← Polynomial.count_roots,h.roots_charpoly_eq_eigenvalues,
    Multiset.count_map] at he
  simp only [Function.comp_apply,RCLike.ofReal_real_eq_id,id_eq] at he
  apply he.trans
  rw [Finset.card,Finset.filter_val]

theorem eigen_trace (h : A.PosSemidef) {k : ℝ}
    (hd : ∀ r : ℝ, 0 < r → ∀ v : J → ℝ, v ≠ 0 → A *ᵥ v = r • v →
      k ≤ finrank ℝ (eigenspace (toLin' A) r)) (i : J) :
    k * h.1.eigenvalues i ≤ A.trace := by
  rw [h.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rcases (h.eigenvalues_nonneg i).eq_or_lt with he | he
  · rw [← he,mul_zero]
    exact sum_nonneg fun j _ ↦ h.eigenvalues_nonneg j
  have hn : (h.1.eigenvectorBasis i).ofLp ≠ 0 :=
    fun hz ↦ h.1.eigenvectorBasis.orthonormal.ne_zero i ((WithLp.ofLp_eq_zero _).mp hz)
  have hm := hd _ he _ hn (h.1.mulVec_eigenvectorBasis i)
  let S := univ.filter (fun j ↦ h.1.eigenvalues i = h.1.eigenvalues j)
  have hc : k ≤ S.card := hm.trans (Nat.cast_le.mpr (eigencount h.1 _))
  calc
    _ ≤ (S.card : ℝ) * h.1.eigenvalues i := mul_le_mul_of_nonneg_right hc he.le
    _ = ∑ j ∈ S, h.1.eigenvalues j := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun _ hj ↦ (mem_filter.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ h.eigenvalues_nonneg j

theorem spectral_pairing (h : A.IsHermitian) (u v : J → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = ∑ i, h.eigenvalues i *
      ((u ⬝ᵥ (h.eigenvectorBasis i).ofLp) * (v ⬝ᵥ (h.eigenvectorBasis i).ofLp)) := by
  have hs : Aᵀ = A := (conjTranspose_eq_transpose_of_trivial A).symm.trans h.eq
  have ht := h.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 u) (WithLp.toLp 2 (A *ᵥ v))
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at ht
  rw [dotProduct_comm,← ht]
  apply sum_congr rfl
  intro i _
  rw [dotProduct_comm _ u,dotProduct_comm (A *ᵥ v),dotProduct_mulVec,← mulVec_transpose,
    hs,h.mulVec_eigenvectorBasis,smul_dotProduct,smul_eq_mul,dotProduct_comm _ v]
  ring

theorem trace_form (h : A.PosSemidef) {k : ℝ}
    (hd : ∀ r : ℝ, 0 < r → ∀ v : J → ℝ, v ≠ 0 → A *ᵥ v = r • v →
      k ≤ finrank ℝ (eigenspace (toLin' A) r)) (u : J → ℝ) :
    k * (u ⬝ᵥ (A *ᵥ u)) ≤ A.trace * (u ⬝ᵥ u) := by
  have ht := h.1.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 u) (WithLp.toLp 2 u)
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at ht
  rw [spectral_pairing h.1,← ht,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [dotProduct_comm _ u,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (eigen_trace h hd i) (mul_self_nonneg _)

end
end
end Sudoku
