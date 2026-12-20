module

public import Sudoku.RectangleClose

/-! # The labelled Sudoku rectangle asymptotic, uniformly in the height -/

namespace Sudoku.Rect
public section
open Filter Topology

theorem Q_tendsto_one : DependenceEstimate :=
  Stack.dependence_of_spectrum Stack.interior_spectrum

theorem count_ratio (k h : ℕ → ℕ) (hf : ∀ᶠ m in atTop, Feasible m (k m) (h m)) :
    Tendsto (fun m ↦ (count m (k m) (h m) : ℝ) / mainTerm m (k m) (h m)) atTop (𝓝 1) :=
  ratio_limit interior_estimate Q_tendsto_one k h hf

theorem mainTerm_eq (m k h : ℕ) :
    mainTerm m k h =
      (full m * (m.factorial : ℝ)^(m^2))^k * ((m.factorial : ℝ)^(m*h) * approx m h 0) *
        (approx m k h / (((m^2).factorial : ℝ) / (m.factorial : ℝ)^m)^k)^m := by
  classical
  have hx : (Fintype.card (X m) : ℝ) = ((m^2).factorial : ℝ) / (m.factorial : ℝ)^m := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast card_words m
  rw [mainTerm, hx]

theorem complete_bands (k : ℕ → ℕ) (hk : ∀ᶠ m in atTop, k m ≤ m) :
    Tendsto (fun m ↦ (count m (k m) 0 : ℝ) /
      ((full m * (m.factorial : ℝ)^(m^2))^(k m) *
        (approx m (k m) 0 / (((m^2).factorial : ℝ) / (m.factorial : ℝ)^m)^(k m))^m))
      atTop (𝓝 1) := by
  have hf : ∀ᶠ m in atTop, Feasible m (k m) 0 := by
    filter_upwards [hk, eventually_gt_atTop 0] with m h hm
    exact ⟨hm,h,Or.inl rfl⟩
  have h0 (m) : approx m 0 0 = 1 := by simp [approx]
  simpa only [mainTerm_eq,Nat.mul_zero,pow_zero,h0,mul_one] using
    count_ratio k (fun _ ↦ 0) hf

theorem rectangle_asymptotic : Statement :=
  statement_of_dependence Q_tendsto_one

theorem height_ratio (H : ℕ → ℕ) (hH : ∀ᶠ m in atTop, H m ≤ m^2) :
    Tendsto (fun m ↦ (heightCount m (H m) : ℝ) / heightMain m (H m)) atTop (𝓝 1) :=
  rectangle_asymptotic H hH

/-- The threshold for a given relative error is independent of the height. -/
theorem uniform_ratio {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ H ≤ m^2, |(heightCount m H : ℝ) / heightMain m H - 1| < ε := by
  let err (m H : ℕ) := |(heightCount m H : ℝ) / heightMain m H - 1|
  have worst (m : ℕ) := Finset.exists_max_image (Finset.range (m^2+1)) (err m)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  choose H hH hmax using worst
  have hle (m) : H m ≤ m^2 := Nat.le_of_lt_succ (Finset.mem_range.mp (hH m))
  filter_upwards [(Metric.tendsto_nhds.mp (height_ratio H (Eventually.of_forall hle))) ε hε]
    with m hm h hh
  rw [Real.dist_eq] at hm
  exact lt_of_le_of_lt (hmax m h (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))) hm

end
end Sudoku.Rect
