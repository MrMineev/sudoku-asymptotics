module

public import Sudoku.Margins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A right inverse for the row and column means

We fix the freedom to transfer a constant from one factor to the other by
requiring the column correction to have mean zero.
-/

namespace Sudoku
@[expose] public section
open Finset
noncomputable section
variable {m : ℕ} {δ : ℝ}

structure LineBound (u : Cell m → ℂ) (δ : ℝ) : Prop where
  rows : ∀ i, ∑ j, ‖u (i,j)‖ ≤ (m : ℝ) * δ
  cols : ∀ j, ∑ i, ‖u (i,j)‖ ≤ (m : ℝ) * δ

namespace Scaling

abbrev Pair (m : ℕ) := (Fin m → ℂ) × (Fin m → ℂ)

def avg (f : Fin m → ℂ) := (∑ i, f i) / (m : ℂ)

def row (u : Cell m → ℂ) (i : Fin m) := avg fun j ↦ u (i,j)
def col (u : Cell m → ℂ) (j : Fin m) := avg fun i ↦ u (i,j)

def correct (u : Cell m → ℂ) : Pair m :=
  (fun i ↦ -row u i, fun j ↦ avg (col u) - col u j)

theorem correct_sub (u v : Cell m → ℂ) : correct (u - v) = correct u - correct v := by
  ext i <;> simp [correct, row, col, avg, sum_sub_distrib, sub_div] <;> ring

private theorem avg_bound (hm : 0 < m) {f : Fin m → ℂ} (h : ∑ i, ‖f i‖ ≤ (m : ℝ) * δ) :
    ‖avg f‖ ≤ δ := by
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : (0 : ℝ) < m), mul_comm]
  exact (norm_sum_le _ _).trans h

theorem correct_bound (hm : 0 < m) (hd : 0 ≤ δ) {u : Cell m → ℂ} (h : LineBound u δ) :
    ‖correct u‖ ≤ 2 * δ := by
  have hc (j) : ‖col u j‖ ≤ δ := avg_bound hm (h.cols j)
  have ht : ‖avg (col u)‖ ≤ δ := by
    apply avg_bound hm
    exact (sum_le_sum (s := univ) (fun j _ ↦ hc j)).trans (by simp)
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (by positivity),
    pi_norm_le_iff_of_nonneg (by positivity)]
  constructor
  · intro i
    change ‖-row u i‖ ≤ _
    rw [norm_neg]
    exact (avg_bound hm (h.rows i)).trans (by linarith)
  · intro j
    exact (norm_sub_le _ _).trans (by linarith [hc j])

theorem correct_sums (hm : 0 < m) (u : Cell m → ℂ) :
    (∀ i, ∑ j, (u (i,j) + (correct u).1 i + (correct u).2 j) = 0) ∧
    (∀ j, ∑ i, (u (i,j) + (correct u).1 i + (correct u).2 j) = 0) := by
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he : ∑ i, row u i = ∑ j, col u j := by
    simp only [row, col, avg, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
  have hr (i) : ∑ j, u (i,j) = (m : ℂ) * row u i := by
    rw [row, avg, mul_div_cancel₀ _ hn]
  have hc (j) : ∑ i, u (i,j) = (m : ℂ) * col u j := by
    rw [col, avg, mul_div_cancel₀ _ hn]
  have ht : (m : ℂ) * avg (col u) = ∑ j, col u j := mul_div_cancel₀ _ hn
  constructor
  · intro i
    simp only [correct, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hr, ht]
    ring
  · intro j
    simp only [correct, sum_add_distrib, sum_neg_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hc, he, mul_sub, ht]
    ring

end Scaling
end
end
end Sudoku
