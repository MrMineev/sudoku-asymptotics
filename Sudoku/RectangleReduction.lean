module

public import Sudoku.RectangleFormula
import Sudoku.BandEstimate
import Mathlib.Tactic.Positivity

/-! # Uniform rectangle asymptotic conditional on two estimates

The band error and the forced last word use the proved square-band theorem.
Only the interior stack probabilities and the asymmetric dependence remain.
-/

namespace Sudoku.Rect
@[expose] public section
open Real Filter Topology
noncomputable section

def InteriorEstimate : Prop :=
  ∃ e : ℕ → ℕ → ℕ → ℝ,
    (∀ k h : ℕ → ℕ, Tendsto (fun m : ℕ ↦ (m : ℝ)*e m (k m) (h m)) atTop (𝓝 0)) ∧
    ∀ᶠ m in atTop, ∀ k h : ℕ, h < m → 0 < k → k+1 < m →
      prob m k h = comparison m k h * exp (correction m k h + e m k h)

def DependenceEstimate : Prop :=
  ∀ k h : ℕ → ℕ, (∀ᶠ m in atTop, Feasible m (k m) (h m)) →
    Tendsto (fun m ↦ Q m (k m) (h m)) atTop (𝓝 1)

theorem smaller {a r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (ha : ∀ᶠ m in atTop, |a m| ≤ |r m|) : Tendsto a atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (by simpa [Real.norm_eq_abs] using ha)
    (by simpa using hr.abs)

theorem stack_estimate (hi : InteriorEstimate) :
    ∃ u : ℕ → ℕ → ℕ → ℝ,
      (∀ k h : ℕ → ℕ, Tendsto (fun m : ℕ ↦ (m : ℝ)*u m (k m) (h m)) atTop (𝓝 0)) ∧
      ∀ᶠ m in atTop, ∀ k h : ℕ, Feasible m k h →
        (U m k h : ℝ) = approx m k h * exp (u m k h) := by
  obtain ⟨r,hr,hb⟩ := band_estimate
  obtain ⟨e,he,hp⟩ := hi
  refine ⟨fun m k h ↦ if k = 0 then 0 else if m ≤ k+1 then r m else e m k h, ?_, ?_⟩
  · intro k h
    have ht := hr.abs.add (he k h).abs
    simp only [abs_zero, add_zero] at ht
    apply smaller ht
    apply Eventually.of_forall
    intro m
    rw [abs_of_nonneg (show 0 ≤ |(m : ℝ)*r m| + |(m : ℝ)*e m (k m) (h m)| by positivity)]
    dsimp only
    split_ifs
    · simp only [mul_zero, abs_zero]; positivity
    · apply le_add_of_nonneg_right; positivity
    · apply le_add_of_nonneg_left; positivity
  · filter_upwards [hb,hp] with m hm hprob k h hf
    exact U_approx hf (r m) (e m k h) (by rw [hm,full,exp_add,mul_assoc])
      (hprob k h hf.1)

theorem ratio_of_Q (hi : InteriorEstimate) (k h : ℕ → ℕ)
    (hf : ∀ᶠ m in atTop, Feasible m (k m) (h m))
    (hd : Tendsto (fun m ↦ Q m (k m) (h m)) atTop (𝓝 1)) :
    Tendsto (fun m ↦ (count m (k m) (h m) : ℝ) / mainTerm m (k m) (h m)) atTop (𝓝 1) := by
  obtain ⟨r,hr,hb⟩ := band_estimate
  obtain ⟨u,hu,hs⟩ := stack_estimate hi
  have ht : Tendsto (fun m ↦ (k m : ℝ) * r m) atTop (𝓝 0) := by
    apply smaller hr
    filter_upwards [hf] with m hm
    rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.2.1) (abs_nonneg _)
  have hv : Tendsto (fun m ↦ u m (h m) 0) atTop (𝓝 0) := by
    apply smaller (hu h (fun _ ↦ 0))
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hm)
  have he := (Real.continuous_exp.tendsto _).comp ((ht.add hv).add (hu k h))
  simp only [zero_add, exp_zero, Function.comp_def] at he
  have hq := he.mul hd
  rw [one_mul] at hq
  apply hq.congr'
  filter_upwards [hs,hb,hf] with m hm hb hf
  have : NeZero m := ⟨(Nat.zero_lt_of_lt hf.1).ne'⟩
  exact (ratio_exact hf (r m) (u m (k m) (h m)) (u m (h m) 0)
    (by rw [hb,full,exp_add,mul_assoc]) (hm _ _ hf)
    (by rw [← U_zero]; exact hm _ _ ⟨Nat.zero_lt_of_lt hf.1,hf.1.le,Or.inl rfl⟩)).symm

theorem ratio_limit (hi : InteriorEstimate) (hd : DependenceEstimate) (k h : ℕ → ℕ)
    (hf : ∀ᶠ m in atTop, Feasible m (k m) (h m)) :
    Tendsto (fun m ↦ (count m (k m) (h m) : ℝ) / mainTerm m (k m) (h m)) atTop (𝓝 1) :=
  ratio_of_Q hi k h hf (hd k h hf)

theorem statement_of_estimates (hi : InteriorEstimate) (hd : DependenceEstimate) : Statement := by
  intro H hH
  apply ratio_limit hi hd (fun m ↦ H m / m) (fun m ↦ H m % m)
  filter_upwards [hH,eventually_ge_atTop 1] with m h hm
  exact feasible_height hm h

end
end
end Sudoku.Rect
