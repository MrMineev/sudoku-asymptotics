module

public import Sudoku.FrequencyEnergy

/-! # Removing the grouping of balanced words from the row norms -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset SymbolAction
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ}

def rawGram (S : Positions m) (u v : X m) :=
  𝔼 x, component S u x * component S v x

theorem copies_pos (S : Positions m) (x : X m) : (0 : ℝ) < (copies S x).card :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x,by simp [copies]⟩)

theorem gram_div (S : Positions m) (x y : X m) :
    rowGram S x y = rawGram S x y / ((copies S x).card * (copies S y).card) := by
  simp only [rowGram,rawGram,div_mul_div_comm,expect_univ,NNRat.smul_def,← sum_div]
  rw [mul_div_assoc]

theorem trim_inputs (d : Fin m) (S : Positions m) (x : X m) :
    inputs d S (trim d S x) = copies S x := by
  apply filter_congr
  intro y _
  constructor
  · intro h s hs
    simpa [trim,hs] using (congrFun h s).symm
  · intro h
    funext s
    by_cases hs : s ∈ S
    · simp [trim,hs,h s hs]
    · simp [trim,hs]

theorem grouped_trim (d : Fin m) (S : Positions m) (x y : X m) :
    grouped d S (trim d S x) (trim d S y) = |rawGram S x y| := by
  have he (u) (hu : u ∈ copies S x) (v) (hv : v ∈ copies S y) :
      |rowGram S u v| = |rowGram S x y| := by
    have hx := (mem_filter.mp hu).2
    have hy := (mem_filter.mp hv).2
    simp only [rowGram,component_local S hx,component_local S hy,copies_local S hx,copies_local S hy]
  rw [grouped,trim_inputs,trim_inputs]
  have h : (∑ u ∈ copies S x, ∑ v ∈ copies S y, |rowGram S u v|) =
      ∑ _u ∈ copies S x, ∑ _v ∈ copies S y, |rowGram S x y| :=
    sum_congr rfl fun u hu ↦ sum_congr rfl (he u hu)
  rw [h,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,gram_div,abs_div,
    abs_of_pos (mul_pos (copies_pos S x) (copies_pos S y)),← mul_assoc,
    mul_div_cancel₀ _ (mul_pos (copies_pos S x) (copies_pos S y)).ne']

theorem row_squares (d : Fin m) (S : Positions m) :
    ∑ u, ∑ v, grouped d S u v ^ 2 =
      ∑ x, ∑ y, rawGram S x y ^ 2 / ((copies S x).card * (copies S y).card) := by
  symm
  rw [← sum_fiberwise univ (trim d S)]
  apply sum_congr rfl
  intro u _
  conv_lhs =>
    enter [2,x]
    rw [← sum_fiberwise univ (trim d S)]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sq (grouped d S u v)]
  conv_rhs => lhs; unfold grouped
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [sum_mul]
  apply sum_congr rfl
  intro y hy
  rw [← (mem_filter.mp hx).2,← (mem_filter.mp hy).2,grouped_trim,gram_div,abs_div,
    abs_of_pos (mul_pos (copies_pos S x) (copies_pos S y)),div_mul_eq_mul_div,← sq,sq_abs]

end
end
end Sudoku.Network.Letters
