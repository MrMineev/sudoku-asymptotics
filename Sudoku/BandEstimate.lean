module

public import Sudoku.BandLimit

/-! # The single-band estimate

Both integer calculations below run in the kernel. The first makes the
second a certificate about the polynomial, not just a congruence at one
point. Clearing denominators costs twelve powers of the reciprocal size;
order fourteen therefore leaves a quadratic error.
-/

namespace Sudoku
@[expose] public section
open Mesh Mesh.Formula

namespace Mesh.Formula

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 30000 in
theorem residual_bound : residual.bound 14 < (2^1024 : ℤ).natAbs := by
  decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 30000 in
theorem residual_zero : residual.residue (2^1024) ((2^1024)^14) = 0 := by
  decide +kernel

end Mesh.Formula

theorem Mesh.short_estimate : ShortEstimate := by
  obtain ⟨_,hf,he⟩ := residual.factor residual_bound residual_zero
  exact short_of_factor hf he

theorem band_estimate : BandEstimate := band_of_short short_estimate

theorem statement_iff_Q : SudokuTarget.Statement ↔ DependenceEstimate :=
  statement_iff_dependence band_estimate

theorem statement_of_graph_estimate (hg : GraphEstimate) : SudokuTarget.Statement :=
  statement_of_graphs band_estimate hg

end
end Sudoku
