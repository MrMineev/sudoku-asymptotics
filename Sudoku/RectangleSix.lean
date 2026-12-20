module

public import Sudoku.RectangleRestore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction of partial-stack balance to the first six log coefficients -/

namespace Sudoku.Rect
@[expose] public section
open Mesh Real Filter Topology
noncomputable section
variable {m k h : ℕ} {ζ : ℂ}

def SixEstimate : Prop :=
  ∃ r : ℕ → ℝ, Tendsto (fun m : ℕ ↦ (m:ℝ)*r m) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∀ k h : ℕ, h < m → 0 < k → k+1 < m →
      ∃ (f : Placement m h) (ζ : ℂ), IsPrimitiveRoot ζ (m^6) ∧
        ‖logSix (peak k f ζ) - correction m k h‖ ≤ r m

theorem raw_six (hz : IsPrimitiveRoot ζ (m^6)) (hm : 10^26 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) (f : Placement m h) :
    ∃ E : ℂ, ‖E‖ ≤ logError m ∧
      let z := Complex.exp (logSix (peak k f ζ) - correction m k h + E)
      ‖rawCentral k f ζ - z‖ ≤ ‖z‖ * (2/(m:ℝ)^2) := by
  obtain ⟨E,he,hp⟩ := peak_tail hz (by omega) hg hl hh hk f
  refine ⟨E,he,?_⟩
  dsimp only
  rw [sub_add_eq_add_sub,Complex.exp_sub,← hp,← Complex.ofReal_exp,rawCentral,
    ← sub_div,norm_div,norm_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (restore_product hz hm hg hl hh hk f).trans
    (mul_le_mul_of_nonneg_left (perturb_small (by omega) hg hl (by omega)) (norm_nonneg _))

theorem central_six (hz : IsPrimitiveRoot ζ (m^6)) (hm : 10^26 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) (f : Placement m h)
    (ht : ‖central k f ζ - rawCentral k f ζ‖ ≤ exp (-(m:ℝ)))
    {r : ℝ} (hr : ‖logSix (peak k f ζ) - correction m k h‖ ≤ r)
    (hs : r + logError m ≤ 1) :
    ‖central k f ζ - 1‖ ≤ exp (-(m:ℝ)) + 6/(m:ℝ)^2 + 2*(r + logError m) := by
  obtain ⟨E,he,hu⟩ := raw_six hz hm hg hl hh hk f
  let a := logSix (peak k f ζ) - correction m k h + E
  have ha : ‖a‖ ≤ r + logError m := (norm_add_le _ _).trans (add_le_add hr he)
  have hb := (Complex.norm_exp_sub_one_le (ha.trans hs)).trans
    (mul_le_mul_of_nonneg_left ha (by norm_num))
  have hc : ‖Complex.exp a‖ ≤ 3 := by
    have hx := norm_le_norm_sub_add (Complex.exp a) 1
    rw [norm_one] at hx
    linarith
  rw [add_assoc]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (rawCentral k f ζ) _).trans
  apply add_le_add ht
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp a) _).trans
  refine add_le_add (hu.trans ?_) hb
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2/(m:ℝ)^2)).trans_eq (by ring)

theorem central_of_six (h : SixEstimate) : CentralEstimate := by
  obtain ⟨r,hr,hc⟩ := h
  have hs : Tendsto (fun m : ℕ ↦ (m:ℝ)*(r m + logError m)) atTop (𝓝 0) := by
    simpa only [mul_add,add_zero] using hr.add logError_small
  have ht : Tendsto (fun m : ℕ ↦ r m + logError m) atTop (𝓝 0) := by
    have hu := hs.mul (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    rw [mul_zero] at hu
    apply hu.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    change (m:ℝ)*(r m + logError m)*(m:ℝ)⁻¹ = _
    field_simp
  refine ⟨fun m ↦ exp (-(m:ℝ)) + 6/(m:ℝ)^2 + 2*(r m + logError m),?_,?_⟩
  · have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul 6
    have hv := (he.add hu).add (hs.const_mul 2)
    simp only [mul_zero,add_zero] at hv
    apply hv.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Function.comp_apply,pow_one,Pi.inv_apply]
    field_simp
  filter_upwards [hc,raw_error,growth_large,eventually_ge_atTop (10^26),
    ht.eventually (gt_mem_nhds zero_lt_one)] with m hc he hg hm ht k h hh hk hu
  obtain ⟨f,ζ,hz,hf⟩ := hc k h hh hk hu
  exact ⟨f,ζ,hz,central_six hz hm hg.1 hg.2 hh hu f (he k h hh hu ζ hz f) hf ht.le⟩

theorem statement_of_six (hc : SixEstimate) (hd : DependenceEstimate) : Statement :=
  statement_of_central (central_of_six hc) hd

end
end
end Sudoku.Rect
