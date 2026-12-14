module

public import Sudoku.Kernel
public import Sudoku.Dependence
import Mathlib.Tactic.Ring

/-! # Graph expansion of the dependence factor

Put independent skeletons at all vertices of the complete bipartite graph.
Requiring orthogonality along every edge recovers a labelled square.
Writing each edge density as `1 + centred` gives the diagram sum. -/

namespace Sudoku
@[expose] public section
open Finset SudokuTarget
open scoped Classical
noncomputable section

variable {m : ℕ}
abbrev Side (m : ℕ) := Fin m → Skeleton m
abbrev Pairing (m : ℕ) := Side m × Side m

def leftWord (p : Pairing m) (e : Cell m) := (p.1 e.1).val e.2
def rightWord (p : Pairing m) (e : Cell m) := (p.2 e.2).val e.1
def Compatible (p : Pairing m) : Prop :=
  ∀ e, Orthogonal (leftWord p e) (rightWord p e)

def pairingEquiv (m : ℕ) : {p : Pairing m // Compatible p} ≃ {a : Board m // Good a} where
  toFun p := ⟨fun i j ↦ boxOf (p.property (i, j)),
    fun i ↦ (p.val.1 i).property, fun j ↦ (p.val.2 j).property⟩
  invFun a := ⟨(fun i ↦ ⟨fun j ↦ xWord (a.val i j), a.property.1 i⟩,
    fun j ↦ ⟨fun i ↦ yWord (a.val i j), a.property.2 j⟩), fun e ↦ orthogonal_box (a.val e.1 e.2)⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ Equiv.ext fun _ ↦ rfl)

theorem compatible_count (m : ℕ) :
    (univ.filter (Compatible (m := m))).card = count m := by
  rw [count_eq, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (pairingEquiv m)

theorem pairing_card (m : ℕ) :
    Fintype.card (Pairing m) = skeletonCount m ^ (2 * m) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm 2, pow_mul,
    sq (skeletonCount m ^ m)]
  rfl

def edge (p : Pairing m) (e : Cell m) : ℝ := centred (leftWord p e) (rightWord p e)

def diagram (E : Finset (Cell m)) : ℝ :=
  (∑ p : Pairing m, ∏ e ∈ E, edge p e) / Fintype.card (Pairing m)

theorem diagram_empty (m : ℕ) [NeZero m] : diagram (∅ : Finset (Cell m)) = 1 := by
  have ht : (skeletonCount m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (skeleton_pos m)).ne'
  simp only [diagram, prod_empty, sum_const, card_univ, nsmul_eq_mul, mul_one,
    pairing_card, Nat.cast_pow]
  exact div_self (pow_ne_zero _ ht)

theorem all_edges (p : Pairing m) :
    ∏ e, (1 + edge p e) = if Compatible p then scale m ^ (m ^ 2) else 0 := by
  simp only [edge, one_add_centred, prod_ite_zero, mem_univ, forall_const, prod_const,
    card_univ, Cell, Fintype.card_prod, Fintype.card_fin, ← sq, Compatible]
  congr 1

private theorem normalizer (m : ℕ) (z : ℝ) :
    z * scale m ^ (m ^ 2) / Fintype.card (Pairing m) =
      z * ((m ^ 2).factorial : ℝ) ^ (m ^ 2) / (bandCount m : ℝ) ^ (2 * m) := by
  rw [scale, band_count, pairing_card]
  push_cast
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    show m * (2 * m ^ 2) = m ^ 2 * (2 * m) by ring]
  ring

theorem Q_as_pairings (m : ℕ) [NeZero m] :
    Q m = (∑ p : Pairing m, ∏ e, (1 + edge p e)) / Fintype.card (Pairing m) := by
  simp only [all_edges, ← sum_filter, sum_const, nsmul_eq_mul, compatible_count,
    normalizer, Q_eq]

theorem Q_expansion (m : ℕ) [NeZero m] :
    Q m = ∑ E ∈ (univ : Finset (Cell m)).powerset, diagram E := by
  rw [Q_as_pairings]
  simp only [prod_one_add, diagram, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

end
end
end Sudoku
