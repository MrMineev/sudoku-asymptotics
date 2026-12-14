module

public import Sudoku.OuterTail
public import Sudoku.GraphSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exact relative precision needed from the comparison average -/

namespace Sudoku
@[expose] public section
open Real Filter Topology
noncomputable section

def peak (m : ℕ) : ℂ :=
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((m^4 : ℕ) : ℂ))
  tableAverage ζ (m^4) ((Mesh.comparisonSet m).indicator comparisonRatio)

def PeakEstimate : Prop :=
  Tendsto (fun m : ℕ ↦ (m : ℂ) * (peak m / exp (exponent m) - 1)) atTop (𝓝 0)

def normalizedCount (m : ℕ) : ℝ :=
  skeletonCount m / (skeletonMain m * exp (exponent m))

private theorem small {f : ℕ → ℝ}
    (h : Tendsto (fun m : ℕ ↦ (m : ℝ) * f m) atTop (𝓝 0)) :
    ∀ᶠ m in atTop, |f m| < 1 / 2 := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_zero_iff_norm_tendsto_zero.mp h).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm ht
  rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast] at ht
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hm)) ht

private theorem transfer {f g : ℕ → ℝ}
    (h : Tendsto (fun m : ℕ ↦ (m : ℝ) * f m) atTop (𝓝 0))
    (hfg : ∀ᶠ m in atTop, |g m| ≤ 2 * |f m|) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * g m) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  have ht := h.const_mul (2 : ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [hfg] with m hm
  simp only [norm_mul, Real.norm_eq_abs, Nat.abs_cast]
  rw [mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg m)

theorem band_iff_relative : BandEstimate ↔
    Tendsto (fun m : ℕ ↦ (m : ℝ) * (normalizedCount m - 1)) atTop (𝓝 0) := by
  have hp (m : ℕ) : 0 < skeletonMain m * exp (exponent m) := by
    unfold skeletonMain; positivity
  constructor
  · rintro ⟨r,hr,he⟩
    apply transfer hr
    filter_upwards [small hr, he] with m hm h
    rw [normalizedCount, h, exp_add, ← mul_assoc, mul_div_cancel_left₀ _ (hp m).ne']
    exact abs_exp_sub_one_le (by linarith)
  · intro h
    refine ⟨fun m ↦ log (normalizedCount m), transfer h ?_, ?_⟩
    · filter_upwards [small h] with m hm
      have hb := abs_log_sub_add_sum_range_le
        (show |1 - normalizedCount m| < 1 by rw [abs_sub_comm]; linarith) 0
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_sub_cancel, pow_one] at hb
      rw [abs_sub_comm] at hb
      exact hb.trans ((div_le_iff₀ (by linarith)).mpr (by
        nlinarith [abs_nonneg (normalizedCount m - 1)]))
    · filter_upwards [small h] with m hm
      rw [exp_add, exp_log (by linarith [(abs_lt.mp hm).1] : 0 < normalizedCount m),
        ← mul_assoc, normalizedCount, mul_div_cancel₀ _ (hp m).ne']

theorem peak_error : ∀ᶠ m : ℕ in atTop,
    ‖(normalizedCount m : ℂ) - peak m / exp (exponent m)‖ ≤ exp (-(m : ℝ)) := by
  filter_upwards [Mesh.outer_tail, Mesh.growth_large, eventually_ge_atTop 1] with m h hg hm
  have hp : 0 < skeletonMain m := by unfold skeletonMain; positivity
  have he := h _ (Complex.isPrimitiveRoot_exp (m^4) (by positivity))
  have hb : -(m : ℝ) * Mesh.growth m / 512 ≤ -(m : ℝ) + exponent m := by
    have hr : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hl : 1 / (12 * (m : ℝ)) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    unfold exponent
    linarith [mul_le_mul_of_nonneg_left hg.1 (Nat.cast_nonneg (α := ℝ) m)]
  have hn : (skeletonMain m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [normalizedCount, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul,
    div_mul_eq_div_div, ← sub_div, div_sub' hn, norm_div, norm_div,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hp, abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _), div_le_iff₀ hp,
    ← exp_add, mul_comm _ (skeletonMain m)]
  exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) hp.le)

theorem band_iff_peak : BandEstimate ↔ PeakEstimate := by
  have ht : Tendsto (fun m : ℕ ↦ (m : ℂ) * ((normalizedCount m : ℂ) -
      peak m / exp (exponent m))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hx := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hx
    filter_upwards [peak_error] with m h
    rw [norm_mul, Complex.norm_natCast, Function.comp_apply, pow_one]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)
  rw [band_iff_relative, show (Tendsto (fun m : ℕ ↦ (m : ℝ) * (normalizedCount m - 1))
      atTop (𝓝 0)) ↔ Tendsto (fun m : ℕ ↦ (m : ℂ) * ((normalizedCount m : ℂ) - 1))
      atTop (𝓝 0) by
    rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_zero_iff_norm_tendsto_zero
      (E := ℂ)]
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      norm_mul, Complex.norm_natCast, Real.norm_natCast]]
  constructor
  · intro h
    unfold PeakEstimate
    simpa only [sub_zero, sub_mul, ← mul_sub, sub_sub_sub_cancel_left] using h.sub ht
  · intro h
    unfold PeakEstimate at h
    simpa only [add_zero, ← mul_add, sub_add_sub_cancel] using ht.add h

theorem statement_of_peak (hp : PeakEstimate) (hg : GraphEstimate) : SudokuTarget.Statement :=
  statement_of_graphs (band_iff_peak.mpr hp) hg

end
end
end Sudoku
