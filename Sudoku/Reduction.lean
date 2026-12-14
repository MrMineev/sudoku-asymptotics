module

public import Sudoku.Dependence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Reduction of the multiplicative asymptotic to two estimates

The skeleton exponent must be accurate to `o(1/m)`, not just `o(1)`.
The error is multiplied by `2m` before exponentiation. -/

namespace Sudoku
@[expose] public section
open SudokuTarget Filter Topology Real
noncomputable section

def exponent (m : ℕ) : ℝ :=
  -(m : ℝ) / 2 + 3 / 4 - 1 / (12 * (m : ℝ))

def skeletonMain (m : ℕ) : ℝ :=
  ((m ^ 2).factorial : ℝ) ^ (2 * m) / ((m ^ 3).factorial : ℝ)

/-- The precision required of the single-band enumeration. -/
def BandEstimate : Prop :=
  ∃ r : ℕ → ℝ, Tendsto (fun m : ℕ ↦ (m : ℝ) * r m) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, (skeletonCount m : ℝ) = skeletonMain m * exp (exponent m + r m)

/-- Asymptotic independence, expressed in terms of the coupled box words. -/
def DependenceEstimate : Prop := Tendsto Q atTop (𝓝 1)

theorem exponent_scale (m : ℕ) [NeZero m] (r : ℝ) :
    exp (exponent m + r) ^ (2 * m) =
      exp (-((m : ℝ) ^ 2) + 3 * (m : ℝ) / 2 - 1 / 6) * exp (2 * (m * r)) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  unfold exponent
  push_cast
  field_simp
  ring

theorem ratio_exact (m : ℕ) [NeZero m] (r : ℝ)
    (h : (skeletonCount m : ℝ) = skeletonMain m * exp (exponent m + r)) :
    (count m : ℝ) / mainTerm m = exp (2 * (m * r)) * Q m := by
  apply (div_eq_iff (mainTerm_pos m).ne').mpr
  rw [count_exact, band_count, Nat.cast_mul, Nat.cast_pow, h, mul_pow, mul_pow,
    exponent_scale]
  unfold mainTerm skeletonMain
  dsimp only
  rw [← pow_mul, show m ^ 2 * (2 * m) = 2 * m * m ^ 2 by ring]
  ring

/-- Once the band estimate holds, the ratio tends to one *exactly when* `Q` does. -/
theorem statement_iff_dependence (h : BandEstimate) : Statement ↔ DependenceEstimate := by
  obtain ⟨r, hr, hs⟩ := h
  let f (m : ℕ) := exp (2 * ((m : ℝ) * r m))
  have hf : Tendsto f atTop (𝓝 1) := by
    simpa [f, Function.comp_def] using
      (Real.continuous_exp.tendsto _).comp (hr.const_mul (2 : ℝ))
  have he : (fun m : ℕ ↦ (count m : ℝ) / mainTerm m) =ᶠ[atTop] fun m ↦ f m * Q m := by
    filter_upwards [eventually_ge_atTop 1, hs] with m hm h
    let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
    exact ratio_exact m (r m) h
  rw [statement_iff_ratio, tendsto_congr' he]
  constructor
  · intro ht
    have hd := ht.div hf one_ne_zero
    rw [div_one] at hd
    apply hd.congr
    intro m
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  · intro hq
    simpa using hf.mul (show Tendsto Q atTop (𝓝 1) from hq)

theorem statement_of_estimates (hb : BandEstimate) (hq : DependenceEstimate) : Statement :=
  (statement_iff_dependence hb).mpr hq

end
end
end Sudoku
