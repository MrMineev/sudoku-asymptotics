module

public import Sudoku.PeakReduction
public import Sudoku.ProductTable

/-! # The independent product formula for the comparison region -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section

theorem peak_product {m : ℕ} (hm : 1 < m) :
    peak m = productAverage (Complex.exp (2 * Real.pi * Complex.I / ((m^4 : ℕ) : ℂ)))
      (m^4) ((comparisonSet m).indicator comparisonRatio) := by
  have hq : m^3 < m^4 := Nat.pow_lt_pow_right hm (by decide)
  symm
  apply product_table (by omega) (Complex.isPrimitiveRoot_exp _ (by positivity)) hq
  intro z a b ha hb
  have he : rescale z a b ∈ comparisonSet m ↔ z ∈ comparisonSet m := by
    unfold comparisonSet sparse
    exact saturation_invariant _ z a b ha hb
  by_cases h : z ∈ comparisonSet m
  · rw [Set.indicator_of_mem (he.mpr h), Set.indicator_of_mem h, ratio_invariant m z a b ha hb]
  rw [Set.indicator_of_notMem (mt he.mp h), Set.indicator_of_notMem h]

def cellAverage (ζ : ℂ) (q m : ℕ) (f : ℂ → ℂ) :=
  (∑ k : Fin q, f (ζ ^ k.val) * poissonWeight m (ζ ^ k.val)) / (q : ℂ)

theorem product_factor {m : ℕ} (ζ : ℂ) (q : ℕ) (f : Cell m → ℂ → ℂ) :
    productAverage ζ q (fun z ↦ ∏ e, f e (z e)) = ∏ e, cellAverage ζ q m (f e) := by
  simp only [productAverage, cellAverage, prod_div_distrib, Fintype.prod_sum,
    prod_mul_distrib, prod_const, card_univ, phase, show Fintype.card (Cell m) = m^2 by
      simp [Cell, sq]]

end
end
end Sudoku.Mesh
