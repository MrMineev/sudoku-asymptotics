module

public import Sudoku.Leaves
public import Sudoku.Reduction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith

/-! # From bounds at fixed support sizes to asymptotic independence -/

namespace Sudoku
@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {m : ℕ}

def sizes (E : Finset (Cell m)) : ℕ × ℕ :=
  ((E.image Prod.fst).card, (E.image Prod.snd).card)

theorem sizes_mem (E : Finset (Cell m)) (h : E ∈ graphs m) :
    sizes E ∈ Ico 2 (m + 1) ×ˢ Ico 2 (m + 1) := by
  obtain ⟨hE, hl, hr⟩ := mem_filter.mp h
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hE).1
  have bound (v : Cell m → Fin m) : (E.image v).card < m + 1 :=
    Nat.lt_succ_of_le (by simpa using card_le_univ (E.image v))
  refine mem_product.mpr ⟨mem_Ico.mpr ⟨?_, bound _⟩, mem_Ico.mpr ⟨?_, bound _⟩⟩
  · apply one_lt_card.mpr
    by_contra hn
    apply hr e
    refine ⟨he, fun d hd hde ↦ Prod.ext ?_ hde⟩
    exact by_contradiction fun hne ↦ hn ⟨_, mem_image_of_mem Prod.fst hd, _,
      mem_image_of_mem Prod.fst he, hne⟩
  · apply one_lt_card.mpr
    by_contra hn
    apply hl e
    refine ⟨he, fun d hd hde ↦ Prod.ext hde ?_⟩
    exact by_contradiction fun hne ↦ hn ⟨_, mem_image_of_mem Prod.snd hd, _,
      mem_image_of_mem Prod.snd he, hne⟩

def mass (m a b : ℕ) : ℝ :=
  ∑ E ∈ graphs m with sizes E = (a, b), |diagram E|

private theorem geom_tail (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    ∑ k ∈ Ico 2 n, x ^ k ≤ 2 * x ^ 2 := by
  rw [sum_Ico_eq_sum_range]
  simp_rw [pow_add, ← mul_sum]
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h : 0 ≤ ∑ i ∈ range (n - 2), x ^ i := sum_nonneg fun _ _ ↦ pow_nonneg hx _
  nlinarith [mul_neg_geom_sum x (n - 2), pow_nonneg hx (n - 2)]

theorem graph_error [NeZero m] {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hm : ∀ a ∈ Ico 2 (m + 1), ∀ b ∈ Ico 2 (m + 1), mass m a b ≤ x ^ (a + b)) :
    |Q m - 1| ≤ 4 * x ^ 4 := by
  rw [Q_graphs, add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_fiberwise_of_maps_to sizes_mem, sum_product]
  let s := Ico 2 (m + 1)
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ s, x ^ a * x ^ b := by
      exact sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ by
        rw [← pow_add]
        exact hm a ha b hb
    _ = (∑ a ∈ s, x ^ a) ^ 2 := by rw [sq, sum_mul_sum]
    _ ≤ (2 * x ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ pow_nonneg hx _) (geom_tail _ hx hx') _
    _ = _ := by ring

/-- The bound after summing over all choices of the active bands and stacks. -/
def GraphEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ a ∈ Ico 2 (m + 1), ∀ b ∈ Ico 2 (m + 1), mass m a b ≤ (C / m) ^ (a + b)

theorem dependence_of_graphs (h : GraphEstimate) : DependenceEstimate := by
  obtain ⟨C, hc, h⟩ := h
  have ht : Tendsto (fun m : ℕ ↦ C / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' := (ht.pow 4).const_mul (4 : ℝ)
  rw [zero_pow (by decide : 4 ≠ 0), mul_zero] at ht'
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 2)), h] with m hm hx he
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [Real.dist_eq]
  exact graph_error (div_nonneg hc (Nat.cast_nonneg _)) hx.le he

theorem statement_of_graphs (hb : BandEstimate) (hg : GraphEstimate) : SudokuTarget.Statement :=
  statement_of_estimates hb (dependence_of_graphs hg)

end
end
end Sudoku
