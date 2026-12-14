module

public import Sudoku.Target
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators

/-! # Encoding a Sudoku square by the positions of its symbols in each box -/

namespace Sudoku
@[expose] public section
open SudokuTarget Function
open scoped Classical
noncomputable section

abbrev Symbol (m : ℕ) := Fin (m ^ 2)
abbrev Cell (m : ℕ) := Fin m × Fin m
abbrev Word (m : ℕ) := Symbol m → Fin m
abbrev Box (m : ℕ) := Symbol m ≃ Cell m
abbrev Board (m : ℕ) := Fin m → Fin m → Box m
variable {m : ℕ}

def row (e : Box m) : Word m := fun s ↦ (e s).1
def col (e : Box m) : Word m := fun s ↦ (e s).2

/-- The `m` positions of any one symbol occur at distinct offsets. -/
def Transversal (x : Fin m → Word m) : Prop :=
  ∀ s, Injective fun i ↦ x i s

def Good (a : Board m) : Prop :=
  (∀ i, Transversal fun j ↦ row (a i j)) ∧ (∀ j, Transversal fun i ↦ col (a i j))

def grid (a : Board m) : Grid m :=
  Matrix.of fun i j ↦ (a i.1 j.1).symm (i.2, j.2)

theorem grid_valid_iff (a : Board m) : Valid (grid a) ↔ Good a := by
  constructor
  · rintro ⟨hr, hc, -⟩
    constructor
    · intro i s j k h
      change (a i j s).1 = (a i k s).1 at h
      have he : grid a (i, (a i j s).1) (j, (a i j s).2) =
          grid a (i, (a i j s).1) (k, (a i k s).2) := by
        change (a i j).symm (a i j s) = (a i k).symm ((a i j s).1, (a i k s).2)
        rw [h, Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg Prod.fst (hr _ he)
    · intro j s i k h
      change (a i j s).2 = (a k j s).2 at h
      have he : grid a (i, (a i j s).1) (j, (a i j s).2) =
          grid a (k, (a k j s).1) (j, (a i j s).2) := by
        change (a i j).symm (a i j s) = (a k j).symm ((a k j s).1, (a i j s).2)
        rw [h, Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg Prod.fst (hc _ he)
  · rintro ⟨hr, hc⟩
    refine ⟨?_, ?_, fun i j ↦ (a i j).symm.injective⟩
    · rintro ⟨i, r⟩ ⟨j, c⟩ ⟨k, d⟩ h
      change (a i j).symm (r, c) = (a i k).symm (r, d) at h
      have hj : j = k := by
        apply hr i ((a i j).symm (r, c))
        change (a i j ((a i j).symm (r, c))).1 = (a i k ((a i j).symm (r, c))).1
        rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
      subst k
      exact congrArg (Prod.mk j) (congrArg Prod.snd ((a i j).symm.injective h))
    · rintro ⟨j, c⟩ ⟨i, r⟩ ⟨k, t⟩ h
      change (a i j).symm (r, c) = (a k j).symm (t, c) at h
      have hi : i = k := by
        apply hc j ((a i j).symm (r, c))
        change (a i j ((a i j).symm (r, c))).2 = (a k j ((a i j).symm (r, c))).2
        rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
      subst k
      exact congrArg (Prod.mk i) (congrArg Prod.fst ((a i j).symm.injective h))

def positions (A : Grid m) (h : Valid A) : Board m := fun i j ↦
  (Equiv.ofBijective (fun p : Cell m ↦ A (i, p.1) (j, p.2))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨h.2.2 i j, by simp [Cell, sq]⟩)).symm

theorem grid_positions (A : Grid m) (h : Valid A) : grid (positions A h) = A := rfl

theorem grid_injective : Injective (grid (m := m)) := by
  intro a b h
  funext i j
  have he : (a i j).symm = (b i j).symm := by
    apply Equiv.ext
    intro p
    exact congrArg (fun A : Grid m ↦ A (i, p.1) (j, p.2)) h
  exact congrArg Equiv.symm he

def boardEquiv (m : ℕ) : {a : Board m // Good a} ≃ {A : Grid m // Valid A} where
  toFun a := ⟨grid a.val, (grid_valid_iff _).mpr a.property⟩
  invFun A := ⟨positions A.val A.property, (grid_valid_iff _).mp A.property⟩
  left_inv _ := Subtype.ext (grid_injective rfl)
  right_inv _ := rfl

theorem count_eq (m : ℕ) :
    count m = (Finset.univ.filter (Good (m := m))).card := by
  unfold count
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (boardEquiv m).symm

theorem card_box (m : ℕ) : Fintype.card (Box m) = (m ^ 2).factorial := by
  have e : Symbol m ≃ Cell m := Fintype.equivOfCardEq (by simp [Symbol, Cell, sq])
  rw [Fintype.card_equiv e, Fintype.card_fin]

theorem card_board (m : ℕ) :
    Fintype.card (Board m) = (m ^ 2).factorial ^ (m ^ 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, card_box, Fintype.card_fin, ← pow_mul, ← sq]

end
end
end Sudoku
