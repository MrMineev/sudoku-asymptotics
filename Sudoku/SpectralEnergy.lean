module

public import Sudoku.PolarMoments

/-! # A single scalar estimate suffices for the Sudoku count

`1 + absolute` is the density kernel of the spectral absolute value
of the one-box transition. The constant mode is restored before taking
the product, and removed after averaging the two skeletons.
-/

namespace Sudoku.Network
@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators Real
noncomputable section
variable {m : ℕ}

def W (m : ℕ) : ℝ :=
  (𝔼 z : Skeleton m, 𝔼 w : Skeleton m,
    ∏ i, (1 + absolute m (z.val i) (w.val i))) - 1

theorem W_eq_energy (m : ℕ) [NeZero m] : W m = energy (weight m) m := by
  have : Nonempty (Skeleton m) := Fintype.card_pos_iff.mp (skeleton_pos m)
  have he (S : Finset (Fin m)) :
      contribution S = (if S = ∅ then 1 else 0) + weight m S.card ^ 2 := by
    by_cases hs : S = ∅
    · simp [hs,contribution,weight_zero m 0 (by decide)]
    rw [ite_eq_right hs,zero_add,← polar_rms false S (nonempty_iff_ne_empty.mpr hs),
      polar_moment]
  rw [W,sub_eq_iff_eq_add]
  simp only [prod_one_add,expect_sum_comm]
  change ∑ S ∈ (univ : Finset (Fin m)).powerset, contribution S = _
  simp only [he,sum_add_distrib,sum_ite_eq',empty_mem_powerset,ite_true,
    sum_powerset_apply_card (fun d ↦ weight m d ^ 2),card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_comm _ _

theorem W_nonneg (m : ℕ) [NeZero m] : 0 ≤ W m := by
  rw [W_eq_energy,energy]
  exact sum_nonneg fun _ _ ↦ by positivity

theorem polar_control [NeZero m] (hm : 8 ≤ m) :
    DiagramControl m (weight m) (4/m) := by
  have := words_nonempty m
  exact diagram_control (by positivity) (polar_factors m)
    ((polar_feature _ _).local_bounds hm fun S hs ↦ (polar_rms _ S hs).le)
    ((polar_feature _ _).local_bounds hm fun S hs ↦ (polar_rms _ S hs).le)

theorem graph_bound_W (hm : 8 ≤ m) (a b : ℕ) :
    mass m a b ≤ (Real.exp 1 * (4/m * √(W m)))^(a+b) := by
  let _ : NeZero m := ⟨by omega⟩
  apply mass_le_energy (by omega) (by positivity) (Real.sqrt_nonneg _)
    (weight_zero m) _ (polar_control hm)
  rw [Real.sq_sqrt (W_nonneg m),W_eq_energy]

theorem graphs_of_bounded_W {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ᶠ m : ℕ in atTop, W m ≤ D^2) : GraphEstimate := by
  apply graphs_of_energy (C := 4) (by norm_num) hd
  filter_upwards [eventually_ge_atTop 8,h] with m hm h
  let _ : NeZero m := ⟨by omega⟩
  exact ⟨_,weight_zero m,(W_eq_energy m).symm.le.trans h,polar_control hm⟩

theorem statement_of_bounded_W {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ᶠ m : ℕ in atTop, W m ≤ D^2) : SudokuTarget.Statement :=
  statement_of_graph_estimate (graphs_of_bounded_W hd h)

/-- For a ratio limit, even subquadratic growth suffices. -/
theorem statement_of_subquadratic_W
    (h : Tendsto (fun m : ℕ ↦ W m / (m:ℝ)^2) atTop (𝓝 0)) : SudokuTarget.Statement := by
  have ht : Tendsto (fun m : ℕ ↦ Real.exp 1 * (4/m * √(W m))) atTop (𝓝 0) := by
    have hu := (h.sqrt.const_mul 4).const_mul (Real.exp 1)
    rw [Real.sqrt_zero,mul_zero,mul_zero] at hu
    apply hu.congr'
    filter_upwards [eventually_ge_atTop 1] with m hm
    let _ : NeZero m := ⟨by omega⟩
    rw [Real.sqrt_div (W_nonneg m),Real.sqrt_sq (Nat.cast_nonneg _)]
    ring
  apply statement_iff_Q.mpr
  have ht' := (ht.pow 4).const_mul (4 : ℝ)
  rw [zero_pow (by decide : 4 ≠ 0),mul_zero] at ht'
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 8,ht.eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 2))] with m hm hx
  let _ : NeZero m := ⟨by omega⟩
  rw [Real.dist_eq]
  exact graph_error (by positivity) hx.le fun a _ b _ ↦ graph_bound_W hm a b

end
end
end Sudoku.Network
