module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-!
# A multiplicative asymptotic for labelled Sudoku squares

`SudokuTarget.Statement` is the proposed formula (1.1), not a proof of it.
The product indexing follows the convention of Matrix.IsSudokuMatrix in
PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration.
This standalone statement requires only Mathlib.
-/

namespace SudokuTarget
@[expose] public section

open Asymptotics Filter Topology

/-- A row is a band and an offset; a column is a stack and an offset. -/
abbrev Grid (m : ℕ) :=
  Matrix (Fin m × Fin m) (Fin m × Fin m) (Fin (m ^ 2))

/-- In each line and each box the `m²` entries are distinct. -/
def Valid {m : ℕ} (A : Grid m) : Prop :=
  (∀ r, Function.Injective (A r)) ∧
  (∀ c, Function.Injective fun r ↦ A r c) ∧
  (∀ b s : Fin m, Function.Injective fun p : Fin m × Fin m ↦ A (b, p.1) (s, p.2))

/-- No quotient by symmetries, including relabellings of the symbols. -/
noncomputable def count (m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (Valid (m := m))).card

/-- The proposed main term, with all divisions performed in the real numbers. -/
noncomputable def mainTerm (m : ℕ) : ℝ :=
  let N := m ^ 2
  (m.factorial : ℝ) ^ (2 * m * N) / (N.factorial : ℝ) ^ N *
    ((N.factorial : ℝ) ^ (2 * m) / ((m ^ 3).factorial : ℝ)) ^ (2 * m) *
    Real.exp (-((m : ℝ) ^ 2) + 3 * (m : ℝ) / 2 - 1 / 6)

/-- The open target concerns the count itself, not its `m⁴`-th root. -/
def Statement : Prop :=
  (fun m : ℕ ↦ (count m : ℝ)) ~[atTop] mainTerm

theorem mainTerm_pos (m : ℕ) : 0 < mainTerm m := by
  have hf (k : ℕ) : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have := hf m
  have := hf (m ^ 2)
  have := hf (m ^ 3)
  unfold mainTerm
  dsimp only
  positivity

/-- Check that the asymptotic notation expresses exactly the desired ratio limit. -/
theorem statement_iff_ratio :
    Statement ↔ Tendsto (fun m : ℕ ↦ (count m : ℝ) / mainTerm m) atTop (𝓝 1) :=
  isEquivalent_iff_tendsto_one (v := mainTerm) (u := fun m ↦ (count m : ℝ))
    (Eventually.of_forall fun m ↦ (mainTerm_pos m).ne')

end
end SudokuTarget
