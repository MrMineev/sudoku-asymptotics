module

public import Sudoku.ScaledCumulant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Recovering the band asymptotic from the low coefficients -/

namespace Sudoku.Mesh
@[expose] public section
open Formula Filter Topology

theorem short_of_factor {f : ℂ → ℂ} (hf : Continuous f)
    (he : ∀ x, residual.atX x = x^14 * f x) : ShortEstimate := by
  have hx : Tendsto invSize atTop (𝓝 0) := by
    unfold invSize
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hd : Tendsto (fun m ↦ denom.atX (invSize m)) atTop (𝓝 1) := by
    rw [← denom_zero]
    exact (denom.poly.continuous_aeval.tendsto 0).comp hx
  have ht := ((hx.mul ((hf.tendsto 0).comp hx)).div
    ((hd.pow 6).const_mul 933120) (by norm_num)).add_const (25/12)
  rw [zero_mul,zero_div,zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 6,hd.eventually_ne one_ne_zero] with m hm hD
  have h := (atX_residual hm).symm.trans (he (invSize m))
  have hm' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change invSize m * f (invSize m) / (933120 * denom.atX (invSize m) ^ 6) + 25/12 = _
  have hx' : invSize m ≠ 0 := inv_ne_zero hm'
  rw [show (m:ℂ) = (invSize m)⁻¹ by simp [invSize]]
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 12 hx')
  linear_combination -48 * h

theorem band_of_short (hs : ShortEstimate) : BandEstimate := by
  apply band_iff_peak.mpr
  apply peak_of_cumulants
  rwa [cumulants_iff_sixth,sixth_iff_full,full_iff_sparse,sparse_iff_last_three,
    last_three_iff_word,word_iff_pattern,pattern_iff_short]

end
end Sudoku.Mesh
