module

public import Sudoku.RectangleTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sufficient relative precision of the central Poisson average -/

namespace Sudoku.Rect
@[expose] public section
open Real Filter Topology
noncomputable section
variable {m k h : ℕ}

def relative (m k h : ℕ) :=
  prob m k h / (comparison m k h * exp (correction m k h))

def central (k : ℕ) (f : Placement m h) (ζ : ℂ) :=
  poisson ζ (m^6) h ((region m k).indicator (ratio f)) / exp (correction m k h)

def CentralEstimate : Prop :=
  ∃ r : ℕ → ℝ, Tendsto (fun m : ℕ ↦ (m:ℝ)*r m) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∀ k h : ℕ, h < m → 0 < k → k+1 < m →
      ∃ (f : Placement m h) (ζ : ℂ), IsPrimitiveRoot ζ (m^6) ∧ ‖central k f ζ - 1‖ ≤ r m

theorem correction_lower (hh : h < m) (hk : k+1 < m) :
    -(m:ℝ)/2 ≤ correction m k h := by
  have hm : 0 < m := by omega
  have ht : (h:ℝ)/m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hh.le)
  have hu : (k:ℝ)+1 ≤ m := by exact_mod_cast hk.le
  have hd : 0 ≤ (m:ℝ)-k-h/(m:ℝ) := by linarith
  have hz : 0 ≤ h/(m:ℝ)*(1-h/(m:ℝ)) := mul_nonneg (by positivity) (sub_nonneg.mpr ht)
  unfold correction
  dsimp only
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  linarith

theorem relative_error : ∀ᶠ m : ℕ in atTop, ∀ k h : ℕ, h < m → k+1 < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^6) → ∀ f : Placement m h,
    ‖(relative m k h : ℂ) - central k f ζ‖ ≤ exp (-(m:ℝ)) := by
  filter_upwards [central_error,Mesh.growth_large] with m he hg k h hh hk ζ hz f
  have hp := comparison_pos m k h
  have hn : (comparison m k h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [relative,central,Complex.ofReal_div,Complex.ofReal_mul,div_mul_eq_div_div,
    ← sub_div,div_sub' hn,norm_div,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos (exp_pos _),
    div_le_iff₀ (exp_pos _),div_le_iff₀ hp,← exp_add,mul_comm _ (comparison m k h)]
  apply (he k h hh hk ζ hz f).trans
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [exp_le_exp]
  linarith [correction_lower hh hk,mul_le_mul_of_nonneg_left hg.1 (Nat.cast_nonneg (α := ℝ) m)]

theorem interior_of_central (hc : CentralEstimate) : InteriorEstimate := by
  obtain ⟨r,hr,hc⟩ := hc
  let a (m : ℕ) := exp (-(m:ℝ)) + r m
  have ha : Tendsto (fun m : ℕ ↦ (m:ℝ)*a m) atTop (𝓝 0) := by
    have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,pow_one,zero_add,a,mul_add] using ht.add hr
  have hs : ∀ᶠ m in atTop, a m < 1/2 := by
    filter_upwards [eventually_ge_atTop 1,(tendsto_zero_iff_norm_tendsto_zero.mp ha).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with m hm ht
    rw [Real.norm_eq_abs,abs_mul,Nat.abs_cast] at ht
    exact (le_abs_self _).trans_lt ((le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hm)).trans_lt ht)
  have he : ∀ᶠ m in atTop, ∀ k h : ℕ, h < m → 0 < k → k+1 < m →
      0 < relative m k h ∧ |log (relative m k h)| ≤ 2*a m := by
    filter_upwards [hc,relative_error,hs] with m hpeak herr hs k h hh hk hu
    obtain ⟨f,ζ,hz,ht⟩ := hpeak k h hh hk hu
    have hx : |relative m k h - 1| ≤ a m := by
      have h₁ := (norm_sub_le_norm_sub_add_norm_sub (relative m k h : ℂ) (central k f ζ) 1).trans
        (add_le_add (herr k h hh hu ζ hz f) ht)
      simpa only [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h₁
    have hl := abs_lt.mp (hx.trans_lt hs)
    refine ⟨by linarith,?_⟩
    have hb := abs_log_sub_add_sum_range_le
      (show |1 - relative m k h| < 1 by rw [abs_sub_comm]; linarith) 0
    simp only [Finset.range_zero,Finset.sum_empty,zero_add,sub_sub_cancel,pow_one] at hb
    rw [abs_sub_comm] at hb
    apply hb.trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (relative m k h - 1)]
  refine ⟨fun m k h ↦ if h < m ∧ 0 < k ∧ k+1 < m then log (relative m k h) else 0,?_,?_⟩
  · intro k h
    have ht := ha.const_mul 2
    rw [mul_zero] at ht
    apply smaller ht
    filter_upwards [he] with m hm
    split
    · rename_i hp
      rw [abs_mul,Nat.abs_cast,mul_left_comm (2:ℝ),abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left ((hm _ _ hp.1 hp.2.1 hp.2.2).2.trans
        (le_abs_self _)) (Nat.cast_nonneg _)
    · simp only [mul_zero,abs_zero]; exact abs_nonneg _
  · filter_upwards [he] with m hm k h hh hk hu
    have hp := comparison_pos m k h
    rw [ite_eq_left ⟨hh,hk,hu⟩,exp_add,exp_log (hm k h hh hk hu).1,← mul_assoc,
      relative,mul_div_cancel₀ _ (by positivity)]

theorem statement_of_central (hc : CentralEstimate) (hd : DependenceEstimate) : Statement :=
  statement_of_estimates (interior_of_central hc) hd

end
end
end Sudoku.Rect
