module

public import Sudoku.RectangleShare
meta import Lean

/-! # Share syntactically identical subcircuits before integer evaluation

The only proof produced by the elaborator is reflexivity: the kernel
checks that the reduced term is definitionally equal to `packed`.
-/

namespace Sudoku.Rect.Circuit
open Lean

set_option maxHeartbeats 256000000
set_option maxRecDepth 30000

elab "reduceCircuit" : term => do
  let e ← Meta.reduce (mkConst ``packed) true false false
  pure (ShareCommon.shareCommon e)

@[expose] public noncomputable def dag : Circuit := reduceCircuit

public theorem dag_eq : dag = packed := by
  run_tac do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (mkConst ``dag))

end Sudoku.Rect.Circuit
