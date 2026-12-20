module

public import Sudoku.DiscSaving

/-! # Multiplicative asymptotic for the number of labelled Sudoku squares -/

@[expose] public section
open Filter Topology

namespace Sudoku.Network

theorem small_subquadratic :
    Tendsto (fun m : ℕ ↦ Masking.smallTotal m / (m : ℝ)^2) atTop (𝓝 0) :=
  Masking.small_of_table (Masking.table_of_disc Disc.bound)

theorem W_subquadratic :
    Tendsto (fun m : ℕ ↦ W m / (m : ℝ)^2) atTop (𝓝 0) :=
  Compression.W_of_smallTotal small_subquadratic

theorem W_bounded : ∃ B : ℝ, ∀ᶠ m : ℕ in atTop, W m ≤ B := by
  obtain ⟨B,hB⟩ := Masking.bounded_small (Masking.table_of_disc Disc.bound)
  refine ⟨B + 2, ?_⟩
  filter_upwards [Compression.W_small,hB] with m hm h
  exact hm.trans (add_le_add h (mul_le_of_le_one_right (by norm_num)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))))

theorem graph_estimate : GraphEstimate := by
  obtain ⟨B,hB⟩ := W_bounded
  apply graphs_of_bounded_W (Real.sqrt_nonneg |B|)
  rw [Real.sq_sqrt (abs_nonneg _)]
  exact hB.mono fun _ h ↦ h.trans (le_abs_self _)

end Sudoku.Network

theorem Sudoku.Q_tendsto_one : Tendsto Sudoku.Q atTop (𝓝 1) :=
  Sudoku.dependence_of_graphs Sudoku.Network.graph_estimate

namespace SudokuTarget

theorem sudoku_asymptotic : Statement :=
  Sudoku.statement_of_estimates Sudoku.band_estimate Sudoku.Q_tendsto_one

theorem count_ratio :
    Tendsto (fun m : ℕ ↦ (count m : ℝ) / mainTerm m) atTop (𝓝 1) :=
  statement_iff_ratio.mp sudoku_asymptotic

end SudokuTarget
end
