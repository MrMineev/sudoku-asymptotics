module

public import Sudoku.RectangleJointDegree

/-! # Uniform balance for partial Sudoku stacks, including the forced last word -/

namespace Sudoku.Rect
@[expose] public section
open Filter Topology

theorem compressed_estimate : CompressedEstimate :=
  Circuit.compressed_of_residual Circuit.residual_degree

theorem six_estimate : SixEstimate :=
  six_of_repeated (repeated_of_arithmetic (arithmetic_of_compressed compressed_estimate))

theorem central_estimate : CentralEstimate := central_of_six six_estimate

theorem interior_estimate : InteriorEstimate := interior_of_central central_estimate

theorem uniform_stack :
    ∃ u : ℕ → ℕ → ℕ → ℝ,
      (∀ k h : ℕ → ℕ, Tendsto (fun m : ℕ ↦ (m : ℝ)*u m (k m) (h m)) atTop (𝓝 0)) ∧
      ∀ᶠ m in atTop, ∀ k h : ℕ, Feasible m k h →
        (U m k h : ℝ) = approx m k h * Real.exp (u m k h) :=
  stack_estimate interior_estimate

theorem statement_of_dependence (hd : DependenceEstimate) : Statement :=
  statement_of_estimates interior_estimate hd

end
end Sudoku.Rect
