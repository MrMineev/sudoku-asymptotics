module

public import Sudoku.RectangleControlled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform normalization of controlled insertions by the true balance probability -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Filter Topology Real Mesh
noncomputable section
variable {m k h : ℕ} {ζ : ℂ}

theorem relative_range : ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    1/2 ≤ relative m k h ∧ relative m k h ≤ 2 := by
  obtain ⟨r,hr,he⟩ := central_estimate
  have hs := (tendsto_zero_iff_norm_tendsto_zero.mp hr).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  have ht := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [hs,ht,he,relative_error,eventually_ge_atTop 1] with m hc ht he hx hm k h hh hp hk
  obtain ⟨f,ζ,hz,hf⟩ := he k h hh hp hk
  change exp (-(m:ℝ)) < 1/4 at ht
  rw [Real.norm_eq_abs,abs_mul,Nat.abs_cast] at hc
  have hb : r m ≤ 1/4 := (le_abs_self _).trans
    ((le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hm)).trans hc.le)
  have hd := (norm_sub_le_norm_sub_add_norm_sub (relative m k h : ℂ) (central k f ζ) 1).trans
    (add_le_add (hx k h hh hk ζ hz f) hf)
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hd
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  constructor <;> linarith

theorem peak_uniform : ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^6) → ∀ f : Placement m h,
      ‖peak k f ζ 1‖ ≤ 6 * exp (correction m k h) := by
  have ht := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [growth_large,relative_range,relative_error,raw_error,ht,eventually_ge_atTop (10^26)]
    with m hg hr he hu ht hm k h hh hp hk ζ hz f
  change exp (-(m:ℝ)) < 1/2 at ht
  obtain ⟨hl,hr⟩ := hr k h hh hp hk
  have ha := (norm_sub_le_norm_sub_add_norm_sub (relative m k h : ℂ)
    (central k f ζ) (rawCentral k f ζ)).trans (add_le_add (he k h hh hk ζ hz f) (hu k h hh hk ζ hz f))
  have hb := norm_le_norm_sub_add (rawCentral k f ζ) (relative m k h : ℂ)
  rw [norm_sub_rev,Complex.norm_of_nonneg (by linarith : 0 ≤ relative m k h)] at hb
  have hc : ‖rawCentral k f ζ‖ ≤ 3 := by linarith
  rw [rawCentral,norm_div,Complex.norm_of_nonneg (exp_pos _).le,
    div_le_iff₀ (exp_pos _)] at hc
  have hδ : (1+perturbCost m)^Fintype.card (Index m k) - 1 ≤ 1/2 := by
    apply (perturb_small (by omega) hg.1 hg.2 (by omega)).trans
    have hlm : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hf := (restore_product hz hm hg.1 hg.2 hh hk f).trans
    (mul_le_mul_of_nonneg_left hδ (norm_nonneg _))
  rw [norm_sub_rev] at hf
  linarith only [hc,hf,norm_le_norm_sub_add (peak k f ζ 1)
    (poisson ζ (m^6) h ((Rect.raw m k).indicator (ratio f)))]

def Dominates (m k h : ℕ) (ζ : ℂ) : Prop :=
  0 < prob m k h ∧ ∀ (f : Placement m h) (C : ℝ) (G : Array m k → ℂ),
    Controlled f C G →
    comparison m k h * ‖poisson ζ (m^6) h ((region m k).indicator G)‖ ≤
      prob m k h * (26*C)

theorem dominates : ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^6) → Dominates m k h ζ := by
  filter_upwards [growth_large,relative_range,peak_uniform,eventually_ge_atTop (10^26)]
    with m hg hr hu hm k h hh hp hk ζ hz
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hc := comparison_pos m k h
  have hl := (hr k h hh hp hk).1
  rw [relative,le_div_iff₀ (by positivity)] at hl
  refine ⟨lt_of_lt_of_le (by positivity) hl,?_⟩
  intro f C G H
  have hq : 4*m^2 < m^6 := by
    rw [show m^6 = m^4*m^2 by ring]
    exact Nat.mul_lt_mul_of_pos_right ((show 4 < m by omega).trans_le
      (Nat.le_self_pow (by decide : 4 ≠ 0) _)) (by positivity)
  have hn := H.nonneg
  have he : exp (-(m:ℝ)*growth m/256) ≤ exp (correction m k h) := by
    rw [exp_le_exp]
    linarith [correction_lower hh hk,mul_le_mul_of_nonneg_left hg.1 (Nat.cast_nonneg (α := ℝ) m)]
  have ha := (H.discard hz (by omega) hg.1 hg.2 hh hk hq).trans
    (mul_le_mul_of_nonneg_right he hn)
  have hb := (H.restore hz hm hg.1 hg.2 hh hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hu k h hh hp hk ζ hz f) hn)
      (by norm_num))
  apply (mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _
    (poisson ζ (m^6) h ((Rect.raw m k).indicator G))).trans (add_le_add ha hb)) hc.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (by positivity))
  exact le_of_eq (by ring)

end
end
end Sudoku.Rect.Stack
