import Sudoku
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  for name in [``SudokuTarget.statement_iff_ratio, ``Sudoku.boardEquiv,
      ``Sudoku.band_count, ``Sudoku.balance_prob, ``Sudoku.sum_K, ``Sudoku.count_exact,
      ``Sudoku.Q_graphs, ``Sudoku.graph_error, ``Sudoku.statement_iff_dependence,
      ``Sudoku.statement_of_graphs, ``Sudoku.skeleton_coefficient,
      ``Sudoku.balance_inversion, ``Sudoku.band_iff_fourier, ``Sudoku.permanent_ratio,
      ``Sudoku.permanent_ne_zero, ``Sudoku.column_flatness, ``Sudoku.row_flatness,
      ``Sudoku.exchange_column, ``Sudoku.exchange_row, ``Sudoku.normalized_minor,
      ``Sudoku.local_ratio, ``Sudoku.variation_bound, ``Sudoku.per_deriv,
      ``Sudoku.permanent_log_bound, ``Sudoku.exchange_error, ``Sudoku.minor_exchange,
      ``Sudoku.normalized_expansion_bound, ``Sudoku.entrywise_minor, ``Sudoku.cubicCost_eq,
      ``Sudoku.slope_quadratic, ``Sudoku.logPer_quadratic] do
    let deps ← collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on nonstandard axiom {ax}"
    logInfo m!"{name}: {deps}"
