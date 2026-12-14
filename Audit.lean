import Sudoku
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  for name in [``SudokuTarget.statement_iff_ratio, ``Sudoku.boardEquiv,
      ``Sudoku.band_count, ``Sudoku.balance_prob, ``Sudoku.sum_K, ``Sudoku.count_exact,
      ``Sudoku.Q_graphs, ``Sudoku.graph_error, ``Sudoku.statement_iff_dependence,
      ``Sudoku.statement_of_graphs, ``Sudoku.skeleton_coefficient,
      ``Sudoku.uniform_allocation_count, ``Sudoku.margin_permanent, ``Sudoku.frequency_filter,
      ``Sudoku.margin_projection, ``Sudoku.ratio_invariant, ``Sudoku.table_comparison,
      ``Sudoku.region_comparison, ``Sudoku.tableAverage_one, ``Sudoku.skeleton_comparison,
      ``Sudoku.balance_inversion, ``Sudoku.band_iff_fourier, ``Sudoku.permanent_ratio,
      ``Sudoku.swap_expansion, ``Sudoku.swap_bound, ``Sudoku.loss_sum, ``Sudoku.loss_bound,
      ``Sudoku.permanent_damping, ``Sudoku.PhaseDistanceAtLeast.energy,
      ``Sudoku.PhaseOutliers.distance, ``Sudoku.integrand_decay, ``Sudoku.skeleton_cost,
      ``Sudoku.distance_tail, ``Sudoku.far_tail,
      ``Sudoku.permanent_ne_zero, ``Sudoku.column_flatness, ``Sudoku.row_flatness,
      ``Sudoku.exchange_column, ``Sudoku.exchange_row, ``Sudoku.normalized_minor] do
    let deps ← collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on nonstandard axiom {ax}"
    logInfo m!"{name}: {deps}"
