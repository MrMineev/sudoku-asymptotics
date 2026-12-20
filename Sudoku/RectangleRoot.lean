module

public import Sudoku.RectangleCoupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Contractivity of the polar factor with the constant mode restored -/

namespace Sudoku.Rect
@[expose] public section
open Finset Network Network.Masking Network.Letters Matrix
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ}

theorem transition_form (v : X m → ℝ) :
    (transition m *ᵥ v) ⬝ᵥ (transition m *ᵥ v) ≤ v ⬝ᵥ v := by
  have bound (x : X m) : (∑ y, K x y * v y)^2 ≤ ∑ y, K x y * v y^2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun y ↦ Real.sqrt (K x y))
      (fun y ↦ Real.sqrt (K x y) * v y)
    have he (y : X m) : Real.sqrt (K x y) ^ 2 = K x y :=
      Real.sq_sqrt (by unfold K; split <;> positivity)
    simpa only [← mul_assoc,← sq,mul_pow,he,sum_K,one_mul] using h
  calc
    _ ≤ ∑ x, ∑ y, K x y * v y^2 := sum_le_sum fun x _ ↦ by rw [← sq]; exact bound x
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ ↦ by simp_rw [K_symm _ y,← Finset.sum_mul,sum_K,one_mul,sq]

theorem root_form (v : X m → ℝ) :
    (rootMatrix m *ᵥ v) ⬝ᵥ (rootMatrix m *ᵥ v) ≤
      (Fintype.card (X m):ℝ)^2 * (v ⬝ᵥ v) := by
  let n := (Fintype.card (X m):ℝ)
  let A := rootMatrix m
  have hA : Aᵀ = A := root_transpose _
  have hT : (transition m)ᵀ = transition m := by ext x y; exact K_symm y x
  have hs {B : Matrix (X m) (X m) ℝ} (hb : Bᵀ = B) :
      (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (B^2 *ᵥ v) := by
    rw [sq B,← mulVec_mulVec]
    conv_lhs => lhs; rw [← vecMul_transpose,hb]
    rw [← dotProduct_mulVec]
  have h : (A^2 *ᵥ v) ⬝ᵥ (A^2 *ᵥ v) ≤ n^4 * (v ⬝ᵥ v) := by
    rw [hs (show (A^2)ᵀ = A^2 by rw [sq,transpose_mul,hA]),sq (A^2),root_four,
      Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,← hs hT]
    exact mul_le_mul_of_nonneg_left (transition_form _) (by positivity)
  apply le_of_sq_le_sq _ (mul_nonneg (sq_nonneg _) (SymbolAction.norm_nonneg _))
  rw [hs hA]
  have hc : (v ⬝ᵥ (A^2 *ᵥ v))^2 ≤ (v ⬝ᵥ v) * ((A^2 *ᵥ v) ⬝ᵥ (A^2 *ᵥ v)) := by
    simpa only [dotProduct,← sq] using sum_mul_sq_le_sq_mul_sq univ v (A^2 *ᵥ v)
  apply hc.trans ((mul_le_mul_of_nonneg_left h (SymbolAction.norm_nonneg v)).trans_eq ?_)
  unfold n
  ring

theorem root_contract (v : X m → ℝ) :
    (𝔼 x, (𝔼 t, (1 + polar m false x t) * v t)^2) ≤ 𝔼 t, v t ^ 2 := by
  have := words_nonempty m
  simp only [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,mul_pow,
    ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
  simpa only [rootMatrix,mulVec,dotProduct,of_apply,← sq] using root_form v

end
end
end Sudoku.Rect
