module

public import Sudoku.RowSquares

/-! # Removing the spectral absolute value in a squared row norm -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset SymbolAction Matrix
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ}

def density (m : ℕ) : Kernel m := .of fun x y ↦ 1 + absolute m x y
def transition (m : ℕ) : Kernel m := .of K

theorem absolute_square (m : ℕ) :
    absolute m * absolute m = coupling m * coupling m := by
  have he : (fun r : ℝ ↦ |r| * |r|) = (fun r ↦ id r * id r) := by
    funext r
    simp [← sq,sq_abs]
  rw [absolute,spectralMap_mul,he,← spectralMap_mul,spectralMap_id]

theorem density_square (m : ℕ) :
    density m * (density m)ᵀ =
      (Fintype.card (X m) : ℝ)^2 • (transition m * (transition m)ᵀ) := by
  have hi := spectralMap_invariant (coupling_symm m) (coupling_invariant m)
    (f := abs) abs_zero
  ext x y
  have he : absolute m * (absolute m)ᵀ = coupling m * (coupling m)ᵀ := by
    have ha : (absolute m)ᵀ = absolute m := by
      ext i j; exact spectralMap_symm (coupling_symm m) abs j i
    have hc : (coupling m)ᵀ = coupling m := by ext i j; exact centred_symm j i
    rw [ha,hc,absolute_square]
  have hu := congrFun (congrFun he x) y
  simp only [Matrix.mul_apply,transpose_apply,absolute,coupling,of_apply] at hu
  have ht (j : X m) : (Fintype.card (X m) : ℝ)^2 * (K x j * K y j) =
      (1 + centred x j) * (1 + centred y j) := by unfold centred; ring
  simp only [Matrix.mul_apply,transpose_apply,density,of_apply,Matrix.smul_apply,smul_eq_mul,
    transition,Finset.mul_sum,ht,absolute,add_mul,mul_add,one_mul,mul_one,
    sum_add_distrib,hi.centred,sum_centred]
  exact congrArg (fun r : ℝ ↦ (∑ _ : X m, (1 : ℝ)) + 0 + (0 + r)) hu

theorem marked_idem (S : Positions m) : marked S * marked S = marked S := by
  have hc := commute_layer (fun t ↦ (frame_equivariant m t).comm S) S.card
  rw [marked,Matrix.mul_assoc,← Matrix.mul_assoc (layer _ _),← hc,
    Matrix.mul_assoc (project _),layer_idem (positions_le S),← Matrix.mul_assoc,
    project_nested (Subset.refl _)]

theorem root_square (m : ℕ) :
    (Fintype.card (X m) : ℝ)⁻¹ • (rootMatrix m * (rootMatrix m)ᵀ) = density m := by
  have := words_nonempty m
  have he (w : X m) : (𝔼 j, polar m false w j) = 0 := by
    rw [expect_univ,(polar_feature m false).centred,smul_zero]
  ext x y
  have hu : (𝔼 j, (1 + polar m false x j) * (1 + polar m false y j)) =
      1 + absolute m x y := by
    simp only [add_mul,mul_add,one_mul,mul_one,expect_add_distrib,he,
      Fintype.expect_const,polar_gram,add_zero,zero_add]
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,transpose_apply,rootMatrix,
    density,of_apply,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast] using hu

theorem raw_matrix (S : Positions m) : Matrix.of (rawGram S) = marked S * density m := by
  have hc (x i : X m) : component S x i = (marked S * rootMatrix m) x i := by
    rw [component_symm,component,Matrix.mul_apply]
    exact sum_congr rfl fun j _ ↦ congrArg (marked S x j * ·)
      (congrArg (1 + ·) (polar_symm false i j))
  have he : Matrix.of (rawGram S) = (Fintype.card (X m) : ℝ)⁻¹ •
      ((marked S * rootMatrix m) * (marked S * rootMatrix m)ᵀ) := by
    ext x y
    simp only [rawGram,of_apply,expect_univ,NNRat.smul_def,NNRat.cast_inv,
      NNRat.cast_natCast,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,transpose_apply,hc]
  have ht : (rootMatrix m)ᵀ * marked S = marked S * (rootMatrix m)ᵀ := by
    simpa only [transpose_mul,marked_symm] using congrArg Matrix.transpose (root_commutes S).symm
  rw [he,transpose_mul,marked_symm,ht,← Matrix.mul_assoc,Matrix.mul_assoc (marked S),
    root_commutes,← Matrix.mul_assoc,marked_idem,Matrix.mul_assoc,← root_square,Matrix.mul_smul]

theorem raw_square (S : Positions m) (x : X m) :
    ∑ y, rawGram S x y ^ 2 =
      (Fintype.card (X m) : ℝ)^2 * ∑ y, ((marked S * transition m) x y)^2 := by
  have he : Matrix.of (rawGram S) * (Matrix.of (rawGram S))ᵀ =
      (Fintype.card (X m) : ℝ)^2 •
        ((marked S * transition m) * (marked S * transition m)ᵀ) := by
    rw [raw_matrix,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (density m),
      density_square,Matrix.smul_mul,Matrix.mul_smul,transpose_mul]
    simp only [Matrix.mul_assoc]
  simpa only [Matrix.mul_apply,transpose_apply,of_apply,Matrix.smul_apply,smul_eq_mul,
    sq] using congrFun (congrFun he x) x

def projectedNorm (S : Positions m) :=
  Real.sqrt (∑ x, ∑ y, ((marked S * transition m) x y)^2)

theorem grouped_bound (d : Fin m) (S : Positions m) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x : X m, (Fintype.card (X m) : ℝ) ≤ C * (copies S x).card) :
    Real.sqrt (∑ u, ∑ v, grouped d S u v ^ 2) ≤ C * projectedNorm S := by
  rw [row_squares,projectedNorm,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),Finset.mul_sum]
  apply sum_le_sum
  intro x _
  have hn := words_nonempty m
  have hp : 0 < (Fintype.card (X m) : ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ (C^2),← raw_square,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos (copies_pos S x) (copies_pos S y))]
  have hu := mul_le_mul (h x) (h y) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (h x))
  apply le_trans _ (le_of_eq (show (C * (copies S x).card * (C * (copies S y).card)) *
      rawGram S x y ^ 2 = _ by ring))
  rw [sq (Fintype.card (X m) : ℝ)]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

end
end
end Sudoku.Network.Letters
