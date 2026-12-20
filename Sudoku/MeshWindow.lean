module

public import Sudoku.MaskGauge
public import Sudoku.MeshLoss
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Integrating the intermediate mask window over large permanents -/

namespace Sudoku.Network.Masking
@[expose] public section
open Filter Finset Real Mesh
open scoped Classical
noncomputable section
variable {m L U : ℕ} {R : ℝ}

def large (m : ℕ) (ζ : ℂ) (R : ℝ) : Finset (Frequencies m (m^4)) :=
  univ.filter fun k ↦ exp (-R) ≤ modulus (phase ζ k)

theorem absorb (hl : 100 * log m * m ≤ (L : ℝ)) (hl' : 10 ≤ L) :
    exp (10 * log m * m) * √(2 * (1/2)^L) ≤ exp (-(L : ℝ)/10) := by
  have ht : (10 : ℝ) ≤ L := by exact_mod_cast hl'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),← exp_nat_mul,← exp_nat_mul,
    show (1/2 : ℝ)^L = exp (-(L : ℝ) * log 2) by
      rw [neg_mul,exp_neg,exp_nat_mul,exp_log (by norm_num),one_div,inv_pow],
    show (2 : ℝ) * exp (-(L : ℝ) * log 2) = exp (log 2 + -(L : ℝ) * log 2) by
      rw [exp_add,exp_log (by norm_num)],← exp_add,exp_le_exp]
  norm_num
  linarith [mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ L by linarith))
    (sub_nonneg.mpr (show 1/2 ≤ log 2 by linarith [log_two_gt_d9]))]

theorem large_piece : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    ∀ (R : ℝ) (L U : ℕ), 0 ≤ R → 10 ≤ L → 100 * log m * m ≤ (L : ℝ) →
    threshold R * m ≤ L → threshold R * U ≤ (m : ℝ)^3 →
    ∀ c : Frequencies m (m^4) → Centres m,
      (∀ k ∈ large m ζ R, c k = marginal (phase ζ k)) →
      joint (interval m L U) (piece ζ c (large m ζ R)) ≤ exp (-(L : ℝ)/10) := by
  filter_upwards [absolute_loss,eventually_ge_atTop 2] with m he hm ζ hz R L U hR hL hl h₁ h₂ c hc
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hp : (0 : ℝ) < skeletonCount m := Nat.cast_pos.mpr (skeleton_pos _)
  apply (piece_le _ _ _ _).trans
  rw [div_le_iff₀ hp]
  apply le_trans (b := (∑ k : Frequencies m (m^4),
    ‖(permMatrix (phase ζ k)).permanent‖^(m^2) * √(2 * (1/2)^L)) / ((m^4 : ℕ) : ℝ)^(m^2))
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (large m ζ R))
      (fun _ _ _ ↦ by positivity))
    apply sum_le_sum
    intro k hk
    rw [hc k hk]
    exact uniform_window hm (fun e ↦ by simp [phase,hz.norm'_eq_one (by positivity)])
      hR (mem_filter.mp hk).2 (by omega) h₁ h₂
  rw [← sum_mul,mul_div_right_comm,permanent_average hz]
  apply (mul_le_mul_of_nonneg_right (he ζ hz) (sqrt_nonneg _)).trans
  rw [mul_assoc,mul_comm (exp (-(L : ℝ)/10))]
  exact mul_le_mul_of_nonneg_left (absorb hl hL) hp.le

theorem window_reduction : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    ∀ (R : ℝ) (L U : ℕ), 0 ≤ R → 10 ≤ L → 100 * log m * m ≤ (L : ℝ) →
    threshold R * m ≤ L → threshold R * U ≤ (m : ℝ)^3 →
    ∀ c : Frequencies m (m^4) → Centres m,
    √(∑ p ∈ interval m L U, markedEnergy p) ≤
      exp (-(L : ℝ)/10) + joint (interval m L U) (piece ζ c (large m ζ R)ᶜ) := by
  filter_upwards [large_piece,eventually_ge_atTop 2] with m he hm ζ hz R L U hR hL hl h₁ h₂ c
  have hq : m^2 < m^4 := Nat.pow_lt_pow_right hm (by decide)
  let d := fun k ↦ if k ∈ large m ζ R then marginal (phase ζ k) else c k
  have hd (k) (hk : k ∈ large m ζ R) : d k = marginal (phase ζ k) := ite_eq_left hk
  have ht : piece ζ d (large m ζ R)ᶜ = piece ζ c (large m ζ R)ᶜ := by
    unfold piece
    refine congrArg ((skeletonCount m : ℂ)⁻¹ • ·) ?_
    refine congrArg ((((m^4 : ℕ) : ℂ) ^ (m^2))⁻¹ • ·) ?_
    apply sum_congr rfl
    intro k hk
    rw [show d k = c k from ite_eq_right (mem_compl.mp hk)]
  apply (marked_interval L U ζ hz hq d (large m ζ R)).trans
  rw [ht]
  exact add_le_add (he ζ hz R L U hR hL hl h₁ h₂ d hd) le_rfl

end
end
end Sudoku.Network.Masking
