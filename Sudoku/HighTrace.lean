module

public import Sudoku.HighRank
public import Sudoku.AgreementProjection
import Mathlib.Algebra.Order.Star.Real

/-! # High degree contraction from the fourth trace of the box transition -/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Module Module.End Finset Network.Letters
open scoped Classical
noncomputable section
variable {m t k : ℕ} {A B : Kernel m} {v : X m → ℝ}

theorem Equivariant.mul (ha : Equivariant A) (hb : Equivariant B) :
    Equivariant (A * B) := by
  intro σ x y
  symm
  exact Fintype.sum_equiv (act σ) _ _ fun z ↦ congrArg₂ (· * ·) (ha σ x z).symm (hb σ z y).symm

theorem Equivariant.layer_comm (ha : Equivariant A) (t : ℕ) :
    A * layer m t = layer m t * A := by
  apply commute_layer
  intro u
  rw [frame,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun S _ ↦ (ha.comm S).symm

theorem high_eigen_trace (ha : Equivariant A) (hp : A.PosSemidef)
    {r : ℝ} (he : A *ᵥ v = r • v) (hn : v ≠ 0) (hl : layer m t *ᵥ v = v)
    (ht : t ≤ m^2) (hk : 2*k ≤ t) (hm : 6*k + m ≤ m^2) :
    (2:ℝ)^k * r ≤ A.trace := by
  let S := univ.filter fun j ↦ r = hp.1.eigenvalues j
  have hc : 2^k ≤ S.card :=
    (layer_rank ha he hn hl ht hk hm).trans (eigencount hp.1 r)
  rw [hp.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hc)
  have hr : 0 ≤ r := (mem_filter.mp hj).2.symm ▸ hp.eigenvalues_nonneg j
  apply (mul_le_mul_of_nonneg_right (show (2:ℝ)^k ≤ S.card by exact_mod_cast hc) hr).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ ↦ hp.eigenvalues_nonneg i))
  exact sum_le_sum fun _ hi ↦ (mem_filter.mp hi).2.le

theorem high_form (ha : Equivariant A) (hp : A.PosSemidef) (hl : layer m t *ᵥ v = v)
    (ht : t ≤ m^2) (hk : 2*k ≤ t) (hm : 6*k + m ≤ m^2) :
    (2:ℝ)^k * (v ⬝ᵥ (A *ᵥ v)) ≤ A.trace * (v ⬝ᵥ v) := by
  have he := hp.1.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at he
  rw [spectral_pairing hp.1,← he,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [dotProduct_comm _ v,← mul_assoc]
  let w := (hp.1.eigenvectorBasis i).ofLp
  by_cases hz : layer m t *ᵥ w = 0
  · have h : v ⬝ᵥ w = 0 := by
      conv_lhs => lhs; rw [← hl]
      rw [← vecMul_transpose,layer_symm,← dotProduct_mulVec,hz,dotProduct_zero]
    simp only [show v ⬝ᵥ (hp.1.eigenvectorBasis i).ofLp = 0 from h,mul_zero,le_refl]
  have hf : A *ᵥ (layer m t *ᵥ w) = hp.1.eigenvalues i • (layer m t *ᵥ w) := by
    rw [mulVec_mulVec,ha.layer_comm,← mulVec_mulVec,show A *ᵥ w = _ from
      hp.1.mulVec_eigenvectorBasis i,mulVec_smul]
  exact mul_le_mul_of_nonneg_right (high_eigen_trace ha hp hf hz
    (by rw [mulVec_mulVec,layer_idem ht]) ht hk hm) (mul_self_nonneg _)

def fourthTrace (m : ℕ) := ((transition m)^4).trace

theorem transition_square_symm (m : ℕ) : ((transition m)^2)ᵀ = (transition m)^2 := by
  have h : (transition m)ᵀ = transition m := by ext i j; exact K_symm j i
  rw [sq,transpose_mul,h]

theorem high_transition (hl : layer m t *ᵥ v = v)
    (ht : t ≤ m^2) (hk : 2*k ≤ t) (hm : 6*k + m ≤ m^2) :
    (2:ℝ)^k * (((transition m)^2 *ᵥ v) ⬝ᵥ ((transition m)^2 *ᵥ v)) ≤
      fourthTrace m * (v ⬝ᵥ v) := by
  have ha : Equivariant (transition m) := Network.Agreement.kernel_act
  have h4 : (transition m)^4 = ((transition m)^2)ᵀ * (transition m)^2 := by
    rw [transition_square_symm,← pow_add]
  have he : Equivariant ((transition m)^4) := by
    rw [h4,transition_square_symm,sq (transition m)]
    exact (ha.mul ha).mul (ha.mul ha)
  have hp : ((transition m)^4).PosSemidef := by
    rw [h4,← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  have h := high_form he hp hl ht hk hm
  unfold fourthTrace
  rwa [h4,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,← h4] at h

theorem high_transition_eigen {r : ℝ} (he : transition m *ᵥ v = r • v) (hn : v ≠ 0)
    (hl : layer m t *ᵥ v = v) (ht : t ≤ m^2) (hk : 2*k ≤ t) (hm : 6*k + m ≤ m^2) :
    (2:ℝ)^k * r^4 ≤ fourthTrace m := by
  have hv : 0 < v ⬝ᵥ v := lt_of_le_of_ne (norm_nonneg _)
    (Ne.symm fun h ↦ hn (dotProduct_self_eq_zero.mp h))
  apply le_of_mul_le_mul_right _ hv
  have h := high_transition hl ht hk hm
  rw [sq (transition m),← mulVec_mulVec,he,mulVec_smul,he,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul] at h
  simp only [smul_eq_mul] at h
  exact le_trans (le_of_eq (by ring)) h

end
end
end Sudoku.SymbolAction
