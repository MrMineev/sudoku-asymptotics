module

public import Sudoku.Variation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Logarithmic derivative along a segment from the all-ones matrix -/

namespace Sudoku
@[expose] public section
open Finset Matrix Set
noncomputable section
variable {m : ℕ}

structure Perturbation (E : Square ℂ m) : Prop where
  small : ∀ i j, ‖E i j‖ ≤ 1 / 20
  rows : ∀ i, ∑ j, E i j = 0
  cols : ∀ j, ∑ i, E i j = 0

def line (E : Square ℂ m) (t : ℝ) : Square ℂ m :=
  Matrix.of fun i j ↦ 1 + (t : ℂ) * E i j

def per (E : Square ℂ m) (t : ℝ) := (line E t).permanent

def slope (E : Square ℂ m) (t : ℝ) := variation (line E t) E

theorem per_zero (E : Square ℂ m) : per E 0 = m.factorial := by
  simp [per, line, Matrix.permanent, Fintype.card_perm]

theorem line_le (E : Square ℂ m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i j : Fin m) :
    ‖line E t i j - 1‖ ≤ ‖E i j‖ := by
  simp only [line, of_apply, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem Perturbation.controlled {E : Square ℂ m} (h : Perturbation E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Controlled (line E t) (1 / 20) 0 := by
  refine ⟨fun i j ↦ (line_le E ht i j).trans (h.small i j), ?_, ?_⟩
  · intro i
    simp [line, ← mul_sum, h.rows]
  · intro j
    simp [line, ← mul_sum, h.cols]

theorem Perturbation.nonzero {E : Square ℂ m} (h : Perturbation E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : per E t ≠ 0 :=
  permanent_ne_zero (h.controlled ht).near le_rfl

theorem Perturbation.slope_bound {E : Square ℂ m} (h : Perturbation E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (m : ℝ) ^ 2 * ‖slope E t‖ ≤ 16 * energy E :=
  variation_bound (h.controlled ht) (line_le E ht) h.cols

def tangent (E : Square ℂ m) (t : ℝ) : ℂ :=
  ∑ j, ((line E t).updateCol j (fun i ↦ E i j)).permanent

theorem slope_eq (E : Square ℂ m) (t : ℝ) : slope E t = tangent E t / per E t := by
  simp only [slope, variation, colVariation, tangent, per, div_eq_mul_inv, sum_mul]

private theorem line_deriv (E : Square ℂ m) (t : ℝ) (i j : Fin m) :
    HasDerivAt (fun x ↦ line E x i j) (E i j) t := by
  simpa [line] using
    (((hasDerivAt_id' t).ofReal_comp.mul_const (E i j)).const_add (1 : ℂ))

theorem per_deriv (E : Square ℂ m) (t : ℝ) : HasDerivAt (per E) (tangent E t) t := by
  have h := HasDerivAt.fun_sum (u := (univ : Finset (Equiv.Perm (Fin m))))
    (fun σ _ ↦ HasDerivAt.fun_finsetProd (u := univ) (fun j _ ↦ line_deriv E t (σ j) j))
  apply h.congr_deriv
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold Matrix.permanent
  apply sum_congr rfl
  intro σ _
  rw [← prod_erase_mul _ _ (mem_univ j), updateCol_self, smul_eq_mul]
  congr 1
  exact prod_congr rfl fun k hk ↦ (updateCol_ne (ne_of_mem_erase hk)).symm

theorem per_continuous (E : Square ℂ m) : Continuous (per E) :=
  continuous_iff_continuousAt.mpr fun t ↦ (per_deriv E t).continuousAt

theorem tangent_continuous (E : Square ℂ m) : Continuous (tangent E) := by
  unfold tangent Matrix.permanent
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro σ _
  apply continuous_finsetProd
  intro k _
  by_cases hk : k = j
  · subst k
    simp only [updateCol_self]
    exact continuous_const
  · simp only [updateCol_ne hk]
    exact continuous_iff_continuousAt.mpr fun t ↦ (line_deriv E t (σ k) k).continuousAt

theorem slope_continuousAt (E : Square ℂ m) {t : ℝ} (h : per E t ≠ 0) :
    ContinuousAt (slope E) t := by
  rw [show slope E = fun x ↦ tangent E x / per E x from funext (slope_eq E)]
  exact (tangent_continuous E).continuousAt.div (per_continuous E).continuousAt h

end
end
end Sudoku
