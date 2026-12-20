module

public import Sudoku.SpectralMap
import Mathlib.Tactic.FieldSimp

/-! # Polar factorization of the centred orthogonality kernel

The matrices here use ordinary counting measure. Features carry a
square-root cardinality factor to make their pairings uniform averages.
-/

namespace Sudoku.Network
@[expose] public section
open Matrix Finset SymbolAction
open scoped Classical BigOperators Real
noncomputable section
variable {m : ℕ}

theorem words_nonempty (m : ℕ) : Nonempty (X m) :=
  ⟨xWord (Fintype.equivOfCardEq (by simp [Symbol, Cell, sq]) : Box m)⟩

def coupling (m : ℕ) : Matrix (X m) (X m) ℝ := .of centred

theorem coupling_symm (m : ℕ) : (coupling m).IsHermitian :=
  IsHermitian.ext fun i j ↦ (star_trivial _).trans (centred_symm j i)

theorem coupling_invariant (m : ℕ) : Invariant (coupling m) where
  symbols σ x y := by
    have he : Orthogonal (act σ x) (act σ y) ↔ Orthogonal x y :=
      σ.bijective_comp (fun s ↦ (x.val s,y.val s))
    simp only [coupling,of_apply,centred,K,he]
  rows y p x := by
    have he : Orthogonal (letters p x) y ↔ Orthogonal x y :=
      Equiv.comp_bijective (fun s ↦ (x.val s,y.val s)) (p.prodCongr (Equiv.refl _))
    simp only [coupling,of_apply,centred,K,he]
  centred := sum_centred

def absolute (m : ℕ) := spectralMap (coupling_symm m) abs

def root (b : Bool) (r : ℝ) := if b = true ∧ r < 0 then -√|r| else √|r|

def polar (m : ℕ) (b : Bool) : Feature m (X m) :=
  fun x j ↦ √(Fintype.card (X m) : ℝ) * spectralMap (coupling_symm m) (root b) x j

theorem polar_symm (b : Bool) (x j : X m) : polar m b x j = polar m b j x := by
  rw [polar,polar,spectralMap_symm]

theorem polar_feature (m : ℕ) (b : Bool) : SymmetricFeature (polar m b) := by
  have hi := spectralMap_invariant (coupling_symm m) (coupling_invariant m)
    (f := root b) (by simp [root])
  constructor
  · intro σ x j
    rw [polar,polar,hi.symbols]
  · intro x p j
    rw [polar_symm,polar_symm b x j,polar,polar]
    exact congrArg (_ * ·) (hi.rows x p j)
  · intro x
    simp only [polar,← mul_sum,hi.centred,mul_zero]

theorem polar_pair (b c : Bool) (x y : X m) :
    (𝔼 j, polar m b x j * polar m c y j) =
      spectralMap (coupling_symm m) (fun r ↦ root b r * root c r) x y := by
  have := words_nonempty m
  have hn : (Fintype.card (X m) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [← spectralMap_mul,Matrix.mul_apply,expect_univ,NNRat.smul_def,
    NNRat.cast_inv,NNRat.cast_natCast,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [polar_symm c y j,polar,polar,mul_mul_mul_comm (√_) _ (√_),← sq,
    Real.sq_sqrt (by positivity),inv_mul_cancel_left₀ hn]

theorem polar_factors (m : ℕ) : Factors (polar m false) (polar m true) := by
  have he : (fun r ↦ root false r * root true r) = id := by
    funext r
    by_cases hr : r < 0
    · simp [root,hr,← sq,Real.sq_sqrt (neg_nonneg.mpr hr.le),abs_of_neg hr]
    simp [root,hr,← sq,Real.sq_sqrt (le_of_not_gt hr),abs_of_nonneg (le_of_not_gt hr)]
  intro x y
  rw [polar_pair,he,spectralMap_id]
  rfl

theorem polar_gram (b : Bool) (x y : X m) :
    (𝔼 j, polar m b x j * polar m b y j) = absolute m x y := by
  have he : (fun r ↦ root b r * root b r) = abs := by
    funext r
    rw [← sq,root]
    split <;> simp [Real.sq_sqrt (abs_nonneg _)]
  rw [polar_pair,he]
  rfl

end
end
end Sudoku.Network
