module

public import Sudoku.RatioEnergy
public import Sudoku.BadLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaling a phase matrix without losing its squared-distance bound -/

namespace Sudoku
@[expose] public section
open Finset Scaling Real
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {δ : ℝ} {a b : Fin m → ℂ}

theorem line_cauchy (f : Fin m → ℝ) : (∑ i, f i)^2 ≤ m * ∑ i, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m ↦ (1 : ℝ)) f

theorem residual_energy (u : Cell m → ℂ) : residual u ≤ 2 * m * energySum u := by
  have h (f : Fin m → ℂ) : ‖∑ i, f i‖^2 ≤ m * ∑ i, ‖f i‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (line_cauchy _)
  apply (add_le_add (sum_le_sum (s := univ) fun i _ ↦ h fun j ↦ u (i,j))
    (sum_le_sum (s := univ) fun j _ ↦ h fun i ↦ u (i,j))).trans_eq
  rw [← mul_sum, ← mul_sum, sum_comm (f := fun j i ↦ ‖u (i,j)‖^2), energySum]
  ring

private theorem scaled_entry (h : Scaled z δ a b) (hs : δ ≤ 1 / 45056)
    (hu : ∀ e, ‖z e‖ = 1) (i j : Fin m) :
    ‖rescale z a b (i,j) - 1‖ ≤ 3 ∧
    ‖rescale z a b (i,j) - 1‖ ^ 2 ≤ 2 * ‖z (i,j) - 1‖ ^ 2 +
      16 * (‖a i - 1‖ ^ 2 + ‖b j - 1‖ ^ 2) := by
  have hb : ‖b j‖ ≤ 2 := by
    have ht := norm_le_norm_sub_add (b j) 1
    rw [norm_one] at ht
    linarith [h.right j]
  have ht : ‖rescale z a b (i,j) - 1‖ ≤ ‖z (i,j) - 1‖ + (2 * ‖a i - 1‖ + ‖b j - 1‖) := by
    rw [show rescale z a b (i,j) - 1 =
      z (i,j) - 1 + z (i,j) * (b j * (a i - 1) + (b j - 1)) by unfold rescale; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hu, one_mul]
    apply add_le_add le_rfl
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) le_rfl
  constructor
  · have hd := norm_sub_le (z (i,j)) 1
    rw [hu, norm_one] at hd
    linarith [h.left i,h.right j]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
    sq_nonneg (‖z (i,j) - 1‖ - (2 * ‖a i - 1‖ + ‖b j - 1‖)),
    sq_nonneg (2 * ‖a i - 1‖ - ‖b j - 1‖), sq_nonneg ‖b j - 1‖]

theorem scaled_energy (hm : 0 < m) (h : Scaled z δ a b) (hs : δ ≤ 1 / 45056)
    (hl : LineBound (z - 1) δ) (hu : ∀ e, ‖z e‖ = 1) (hb : ∑ j, (b j - 1) = 0) :
    energySum (rescale z a b - 1) ≤ 66 * energySum (z - 1) := by
  have ht : m * mass (a-1) (b-1) ≤ 4 * energySum (z-1) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
    linarith only [energy h hs hl hu hb, residual_energy (z-1)]
  apply (sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦
    (scaled_entry h hs hu i j).2).trans
  have he := mass_sum (a-1) (b-1)
  simp only [Pi.sub_apply, Pi.one_apply, sum_add_distrib] at he
  simp only [sum_add_distrib, ← mul_sum, he]
  unfold energySum at *
  simp only [Pi.sub_apply, Pi.one_apply] at ht ⊢
  linarith

theorem phase_ratio (hm : 0 < m) (hd : 0 ≤ δ) (hs : δ ≤ 1 / 45056)
    (hl : LineBound (z - 1) δ) (hu : ∀ e, ‖z e‖ = 1) :
    ‖comparisonRatio z‖ ≤ exp (10^10 * energySum (z - 1)) := by
  obtain ⟨a,b,h,hb⟩ := scale_lines_normalized hm hd (by linarith) hl
  obtain ⟨ha,hb'⟩ := h.nonzero (by linarith)
  rw [← ratio_invariant m z a b ha hb']
  apply (centered_ratio hm ⟨h.rows,h.cols⟩ (fun e ↦ (scaled_entry h hs hu e.1 e.2).1)
    (h.lineBound hs hl)).trans
  apply exp_le_exp.mpr
  have hn : 0 ≤ energySum (z - 1) := by unfold energySum; positivity
  linarith [scaled_energy hm h hs hl hu hb]

end
end
end Sudoku
