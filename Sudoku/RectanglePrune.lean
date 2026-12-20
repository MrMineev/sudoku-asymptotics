module

public import Sudoku.RectangleDAG
meta import Lean

/-! # Prune vanishing matching terms before packing their coefficients -/

namespace Sudoku.Rect.Circuit
@[expose] public section

def addTerm : Circuit → Circuit → Circuit
  | num 0, b => b
  | a, num 0 => a
  | a, b => plus a b

def subTerm : Circuit → Circuit → Circuit
  | a, num 0 => a
  | num 1, num 1 => num 0
  | a, b => minus a b

def mulTerm : Circuit → Circuit → Circuit
  | num 0, _ | _, num 0 => num 0
  | num 1, b => b
  | a, num 1 => a
  | a, b => times a b

def prune : Circuit → Circuit
  | num n => num n
  | var i => var i
  | plus a b => addTerm (prune a) (prune b)
  | minus a b => subTerm (prune a) (prune b)
  | times a b => mulTerm (prune a) (prune b)

theorem poly_prune (a : Circuit) : a.prune.poly = a.poly := by
  induction a with
  | num | var => rfl
  | plus a b ha hb =>
    rw [prune,poly,← ha,← hb]
    unfold addTerm
    generalize a.prune = x; generalize b.prune = y
    split <;> simp [poly]
  | minus a b ha hb =>
    rw [prune,poly,← ha,← hb]
    unfold subTerm
    generalize a.prune = x; generalize b.prune = y
    split <;> simp [poly]
  | times a b ha hb =>
    rw [prune,poly,← ha,← hb]
    unfold mulTerm
    generalize a.prune = x; generalize b.prune = y
    split <;> simp [poly]

end
open Lean
set_option maxHeartbeats 128000000
set_option maxRecDepth 30000

elab "pruneCircuit" : term => do
  let e ← Meta.reduce (mkApp (mkConst ``prune) (mkConst ``dag)) true false false
  pure (ShareCommon.shareCommon e)

@[expose] public noncomputable def trimmed : Circuit := pruneCircuit

public theorem trimmed_eq : trimmed = dag.prune := by
  run_tac do
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (mkConst ``trimmed))

end Sudoku.Rect.Circuit
