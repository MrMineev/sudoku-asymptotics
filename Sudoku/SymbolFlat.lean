module

public import Sudoku.SymbolForm
public import Sudoku.DiagramBound
import Mathlib.Algebra.Order.Star.Real

/-! # One-coordinate operator bounds from symmetry alone -/

namespace Sudoku.Network
@[expose] public section
open Matrix Finset Function SymbolAction
open scoped BigOperators Classical
noncomputable section
variable {m : ℕ} {T : Type} [Fintype T]

theorem matrix_flat (B : Matrix T (X m) ℝ) (hm : 8 ≤ m)
    (hi : Invariant (Bᵀ * B)) (u : X m → ℝ) :
    (𝔼 t, (𝔼 j, B t j * u j)^2) ≤ ((4:ℝ)/m)^4 *
      (𝔼 t, 𝔼 j, B t j ^ 2) * (𝔼 j, u j ^ 2) := by
  have hp : (Bᵀ * B).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  have he := hi.form hp hm u
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,trace_mul_comm] at he
  simp only [trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply,dotProduct,mulVec,← sq] at he
  simp only [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,mul_pow,
    ← Finset.mul_sum]
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ (Fintype.card T : ℝ)⁻¹ *
    ((Fintype.card (X m) : ℝ)⁻¹)^2 by positivity) using 1 <;> ring

structure SymmetricFeature (L : Feature m (X m)) : Prop where
  symbols : ∀ σ x j, L (act σ x) (act σ j) = L x j
  letters : ∀ x, Anonymous (L x)
  centred : ∀ x, ∑ j, L x j = 0

variable {L : Feature m (X m)} {S : Finset (Fin m)} {k : Fin m}

theorem SymmetricFeature.moment_act (h : SymmetricFeature L) (S : Finset (Fin m))
    (σ : Equiv.Perm (Symbol m)) (x : Fin m → X m) :
    moment L S (act σ ∘ x) = moment L S x := by
  symm
  apply Fintype.expect_equiv (permuteSkeleton σ)
  intro z
  exact prod_congr rfl fun _ _ ↦ (h.symbols _ _ _).symm

def slice (L : Feature m (X m)) (S : Finset (Fin m)) (k : Fin m) :
    Matrix (Fin m → X m) (X m) ℝ :=
  .of fun x j ↦ moment L S (update x k j)

theorem slice_eq (L : Feature m (X m)) (hk : k ∈ S) (x : Fin m → X m) (j : X m) :
    slice L S k x j = 𝔼 z : Skeleton m, L (z.val k) j *
      ∏ i ∈ S.erase k, L (z.val i) (x i) := by
  apply expect_congr rfl
  intro z _
  rw [← mul_prod_erase _ _ hk,update_self]
  exact congrArg (_ * ·) (prod_congr rfl fun i hi ↦
    congrArg (L _) (update_of_ne (mem_erase.mp hi).1 j x))

theorem SymmetricFeature.gram (h : SymmetricFeature L) (hk : k ∈ S) :
    Invariant ((slice L S k)ᵀ * slice L S k) where
  symbols σ i j := by
    let p : Equiv.Perm (Fin m → X m) := Equiv.arrowCongr (Equiv.refl _) (act σ)
    have he (x : Fin m → X m) (y : X m) :
        slice L S k (p x) (act σ y) = slice L S k x y := by
      have hh : update (p x) k (act σ y) = act σ ∘ update x k y := by
        funext l
        by_cases hl : l = k
        · simp [hl]
        simp only [Function.comp_apply,update_of_ne hl]
        rfl
      exact (congrArg (moment L S) hh).trans (h.moment_act _ _ _)
    symm
    simp only [Matrix.mul_apply,transpose_apply]
    exact Fintype.sum_equiv p _ _ fun x ↦ by rw [he,he]
  rows j π i := by
    have he (x) : slice L S k x (SymbolAction.letters π i) = slice L S k x i := by
      simp only [slice_eq L hk,h.letters _ π i]
    simp only [Matrix.mul_apply,transpose_apply,he]
  centred i := by
    have he (x) : ∑ j, slice L S k x j = 0 := by
      simp only [slice_eq L hk,expect_univ,NNRat.smul_def,← Finset.mul_sum]
      rw [sum_comm]
      simp only [← sum_mul,h.centred,zero_mul,sum_const_zero,mul_zero]
    simp only [Matrix.mul_apply,transpose_apply]
    rw [sum_comm]
    simp only [← mul_sum,he,mul_zero,sum_const_zero]

theorem SymmetricFeature.local_bounds [Nonempty (X m)] (h : SymmetricFeature L)
    (hm : 8 ≤ m) {w : ℕ → ℝ}
    (hw : ∀ S : Finset (Fin m), S.Nonempty → rms (moment L S) ≤ w S.card) :
    LocalBounds L w (4/m) := by
  intro S hs
  refine ⟨hw S hs,?_⟩
  intro k hk u
  apply (matrix_flat _ hm (h.gram hk) u).trans
  change (4 / (m:ℝ))^4 * (𝔼 x, 𝔼 j, moment L S (update x k j) ^ 2) * _ ≤ _
  rw [resample k (fun x ↦ moment L S x ^ 2),← rms_sq,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (rms_nonneg _) (hw S hs) _) (by positivity))
    (expect_nonneg fun _ _ ↦ sq_nonneg _)

end
end
end Sudoku.Network
