module

public import Sudoku.SparseRegion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The close region with radius m^(-9/20) and at most m^(19/20) exceptions -/

namespace Sudoku.Mesh
@[expose] public section
open Real Filter
noncomputable section

def growth (m : ℕ) := (m : ℝ) ^ ((20 : ℝ)⁻¹)
def radius (m : ℕ) := 1 / growth m ^ 9
def cutoff (m : ℕ) := ⌊growth m ^ 19⌋₊ + 1
def tolerance : ℝ := 1 / 10 ^ 22
def comparisonSet (m : ℕ) := sparse m (radius m) (cutoff m)

theorem growth_pow (m : ℕ) : growth m ^ 20 = m := by
  simpa [growth] using rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) m) (by decide : 20 ≠ 0)

theorem growth_large : ∀ᶠ m : ℕ in atTop,
    10 ^ 16 ≤ growth m ∧ log m ≤ growth m / 1000000 := by
  have ht : Tendsto growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 20⁻¹)).bound
    (by norm_num : (0 : ℝ) < 1 / 1000000)
  filter_upwards [ht.eventually (eventually_ge_atTop (10^16)),
    tendsto_natCast_atTop_atTop.eventually hl] with m hm h
  change ‖log m‖ ≤ 1 / 1000000 * ‖growth m‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ growth m)] at h
  exact ⟨hm, by linarith [le_abs_self (log m)]⟩

variable {m : ℕ}

theorem cutoff_small (hg : 10 ^ 16 ≤ growth m) :
    radius m + 3 * cutoff m / (m : ℝ) ≤ 1 / 45056 := by
  have ht : 1 ≤ growth m := by linarith
  have hp : 0 < growth m := by linarith
  have hk : (cutoff m : ℝ) ≤ 2 * growth m ^ 19 := by
    rw [cutoff, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ growth m ^ 19 by positivity), one_le_pow₀ ht (n := 19)]
  have ha : radius m ≤ 1 / growth m :=
    one_div_le_one_div_of_le hp (le_self_pow₀ ht (by decide : 9 ≠ 0))
  have hb : 3 * cutoff m / (m : ℝ) ≤ 6 / growth m := by
    rw [← growth_pow m]
    field_simp
    linarith
  have hc : 1 / growth m + 6 / growth m ≤ 1 / 45056 := by field_simp; linarith
  exact (add_le_add ha hb).trans hc

theorem cutoff_tilt (hm : 0 < m) : tilt m (radius m) = growth m ^ 2 / 128 := by
  have hp : 0 < growth m := by unfold growth; positivity
  rw [tilt, radius, ← growth_pow m]
  field_simp

theorem cutoff_gain (hm : 0 < m) (hg : 10 ^ 16 ≤ growth m)
    (hl : log m ≤ growth m / 1000000) :
    (401000000000 + 2 * log ((m ^ 4 : ℕ) : ℝ)) * m - cutoff m * tilt m (radius m) ≤
      -(m : ℝ) * growth m / 256 := by
  have hk : growth m ^ 19 ≤ (cutoff m : ℝ) := by
    rw [cutoff, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have ha : 401000000000 + 2 * log ((m ^ 4 : ℕ) : ℝ) ≤ growth m / 256 := by
    rw [Nat.cast_pow, log_pow]; norm_num; linarith
  have hb : (m : ℝ) * growth m / 128 ≤ cutoff m * tilt m (radius m) := by
    rw [cutoff_tilt hm, ← growth_pow m]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ growth m ^ 2 / 128))
  linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) m)]

theorem cutoff_error : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m ^ 4) →
    ‖(skeletonCount m : ℂ) -
      (skeletonMain m : ℂ) * tableAverage ζ (m ^ 4) ((comparisonSet m).indicator comparisonRatio) -
      remaining ζ (m ^ 4) (comparisonSet m) tolerance‖ ≤
      skeletonMain m * exp (-(m : ℝ) * growth m / 256) := by
  filter_upwards [growth_large, eventually_ge_atTop 20000000000] with m h hm ζ hz
  obtain ⟨hg,hl⟩ := h
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hq : 16*m^2 ≤ m^4 := by
    rw [show m^4 = m^2 * m^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hq' : m^3 < m^4 := Nat.pow_lt_pow_right (by omega) (by decide)
  have hd : 6 * (tolerance + 16 / ((m^4 : ℕ) : ℝ)) ≤ (1 / 10000000000 : ℝ)^2 := by
    have ht : (20000000000 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Nat.cast_pow]
    unfold tolerance
    have he := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20000000000^4)
      (pow_le_pow_left₀ (by norm_num) ht 4)
    rw [show (16 : ℝ) / (m : ℝ)^4 = 16 * (1 / (m : ℝ)^4) by ring]
    linarith
  have ht : log m + 1 ≤ tilt m (radius m) := by
    rw [cutoff_tilt hm']
    nlinarith
  have hr : 0 ≤ radius m := by unfold radius growth; positivity
  apply (sparse_error hz hm hq hq' hr (by linarith [cutoff_small hg] :
    radius m + 3 * cutoff m / (m : ℝ) ≤ 1 / 4096) hd ht).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (cutoff_gain hm' hg hl))
    (by unfold skeletonMain; positivity)

end
end
end Sudoku.Mesh
