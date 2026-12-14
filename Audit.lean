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
      ``Sudoku.Scaling.step_lip, ``Sudoku.scale_lines, ``Sudoku.Scaled.deviation,
      ``Sudoku.scale_exceptions, ``Sudoku.blockSquare_permanent, ``Sudoku.mem_central,
      ``Sudoku.central_invariant, ``Sudoku.central_nonzero, ``Sudoku.central_comparison,
      ``Sudoku.envelope_change, ``Sudoku.factorial_le_envelope, ``Sudoku.Budget.attain,
      ``Sudoku.permanent_ne_zero_of_means, ``Sudoku.column_change_of_means,
      ``Sudoku.LineBound.block, ``Sudoku.exceptions_nonzero, ``Sudoku.mean_comparison,
      ``Sudoku.envelope_transpose, ``Sudoku.mean_minor_error, ``Sudoku.permanent_derivative,
      ``Sudoku.response_bound, ``Sudoku.regular_pair, ``Sudoku.ratioResponse_bound,
      ``Sudoku.ratio_deriv, ``Sudoku.exceptional_slope, ``Sudoku.logChange_deriv,
      ``Sudoku.ratio_eq_exp, ``Sudoku.exceptional_log, ``Sudoku.exceptional_ratio,
      ``Sudoku.Mild.local_change, ``Sudoku.Mean.local_minor, ``Sudoku.Mean.column,
      ``Sudoku.Mean.variation_bound, ``Sudoku.Mean.permanent_bound,
      ``Sudoku.scale_lines_normalized, ``Sudoku.Scaling.energy, ``Sudoku.Scaling.product_cost,
      ``Sudoku.Scaling.scaled_squares, ``Sudoku.phase_estimate, ``Sudoku.intermediate_bound,
      ``Sudoku.phase_shift, ``Sudoku.mesh_near, ``Sudoku.mesh_im, ``Sudoku.Mesh.balance,
      ``Sudoku.Mesh.cover, ``Sudoku.Mesh.invariant, ``Sudoku.Mesh.cover_sum,
      ``Sudoku.Mesh.charge_identity, ``Sudoku.Mesh.charge, ``Sudoku.Mesh.tilted,
      ``Sudoku.Mesh.cell_bound, ``Sudoku.Mesh.cell_sum, ``Sudoku.Mesh.weight_sum,
      ``Sudoku.Mesh.balanced_sum, ``Sudoku.Mesh.close_sum,
      ``Sudoku.Mesh.half_sum, ``Sudoku.Mesh.kernel_binomial, ``Sudoku.Mesh.scalar_bound,
      ``Sudoku.Mesh.stirling_gap, ``Sudoku.Mesh.middle_identity, ``Sudoku.Mesh.middle_twice,
      ``Sudoku.Mesh.scalar_mass, ``Sudoku.Mesh.mass_ratio, ``Sudoku.Mesh.narrow,
      ``Sudoku.Mesh.broad, ``Sudoku.Mesh.cost_bound, ``Sudoku.Mesh.mass_skeleton,
      ``Sudoku.Mesh.close_tail, ``Sudoku.Mesh.sparse_nonzero, ``Sudoku.Mesh.sparse_comparison,
      ``Sudoku.Mesh.sparse_error, ``Sudoku.Mesh.cutoff_small, ``Sudoku.Mesh.cutoff_error,
      ``Sudoku.swap_expansion, ``Sudoku.swap_bound, ``Sudoku.Mesh.aligned_of_not_spread,
      ``Sudoku.Mesh.spread_or_flip, ``Sudoku.Mesh.deletion, ``Sudoku.Mesh.average_restrict,
      ``Sudoku.Mesh.exterior_step, ``Sudoku.Mesh.deletion_cost, ``Sudoku.Mesh.total_bound,
      ``Sudoku.Mesh.exterior_bound, ``Sudoku.Mesh.remaining_le, ``Sudoku.Mesh.outer_tail,
      ``Sudoku.band_iff_relative, ``Sudoku.peak_error, ``Sudoku.band_iff_peak,
      ``Sudoku.statement_of_peak,
      ``Sudoku.Mesh.mode_rows, ``Sudoku.Mesh.mode_total, ``Sudoku.Mesh.mode_cell,
      ``Sudoku.Mesh.product_table, ``Sudoku.Mesh.peak_product, ``Sudoku.Mesh.product_factor,
      ``Sudoku.Mesh.cell_power, ``Sudoku.Mesh.mixed_difference, ``Sudoku.Mesh.moment_zero,
      ``Sudoku.Mesh.moment_one, ``Sudoku.Mesh.moment_step, ``Sudoku.Mesh.moment_bound,
      ``Sudoku.Mesh.poisson_remainder, ``Sudoku.Mesh.poisson_decay,
      ``Sudoku.ratio_variation, ``Sudoku.centered_ratio, ``Sudoku.scaled_energy,
      ``Sudoku.phase_ratio, ``Sudoku.Mesh.energy_bill, ``Sudoku.Mesh.small_representative,
      ``Sudoku.Mesh.ratio_bill, ``Sudoku.Mesh.raw_error,
      ``Sudoku.balance_inversion, ``Sudoku.band_iff_fourier, ``Sudoku.permanent_ratio,
      ``Sudoku.permanent_ne_zero, ``Sudoku.column_flatness, ``Sudoku.row_flatness,
      ``Sudoku.exchange_column, ``Sudoku.exchange_row, ``Sudoku.normalized_minor] do
    let deps ← collectAxioms name
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on nonstandard axiom {ax}"
    logInfo m!"{name}: {deps}"
