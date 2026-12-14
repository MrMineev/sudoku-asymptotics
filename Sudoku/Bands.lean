module

public import Sudoku.Boxes
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Sum

/-! # Uniform row words and the exact number of fillings of a skeleton -/

namespace Sudoku
@[expose] public section
open scoped Classical
noncomputable section

variable {m : ℕ}

abbrev Fibre (x : Word m) (r : Fin m) := {s // x s = r}
def Balanced (x : Word m) : Prop := ∀ r, Fintype.card (Fibre x r) = m
abbrev X (m : ℕ) := {x : Word m // Balanced x}

/-- Within any fixed row of the box, the columns run through all `m` values. -/
def columns (e : Box m) (r : Fin m) : Fibre (row e) r ≃ Fin m where
  toFun s := col e s.val
  invFun c := ⟨e.symm (r, c), by simp [row]⟩
  left_inv s := by
    apply Subtype.ext
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext s.property.symm rfl
  right_inv c := by simp [col]

def xWord (e : Box m) : X m :=
  ⟨row e, fun r ↦ (Fintype.card_congr (columns e r)).trans (Fintype.card_fin m)⟩

def yWord (e : Box m) : X m := xWord (e.trans (Equiv.prodComm _ _))

abbrev Orders (x : X m) := (r : Fin m) → Fibre x.val r ≃ Fin m

/-- Give each symbol the column assigned by the ordering of its fibre. -/
def fill (x : X m) (p : Orders x) : Box m :=
  (Equiv.sigmaFiberEquiv x.val).symm.trans
    ((Equiv.sigmaCongrRight p).trans (Equiv.sigmaEquivProd _ _))

@[simp] theorem xWord_fill (x : X m) (p : Orders x) : xWord (fill x p) = x :=
  Subtype.ext rfl

def completions (x : X m) : {e : Box m // xWord e = x} ≃ Orders x where
  toFun e := e.property ▸ (show Orders (xWord e.val) from columns e.val)
  invFun p := ⟨fill x p, xWord_fill x p⟩
  left_inv := by
    rintro ⟨e, rfl⟩
    apply Subtype.ext
    apply Equiv.ext
    intro s
    rfl
  right_inv := by
    intro p
    funext r
    apply Equiv.ext
    rintro ⟨s, rfl⟩
    rfl

theorem card_completions (x : X m) :
    Fintype.card {e : Box m // xWord e = x} = m.factorial ^ m := by
  rw [Fintype.card_congr (completions x), Fintype.card_pi]
  have h (r : Fin m) : Fintype.card (Fibre x.val r ≃ Fin m) = m.factorial := by
    let e : Fibre x.val r ≃ Fin m := Fintype.equivOfCardEq
      ((x.property r).trans (Fintype.card_fin m).symm)
    rw [Fintype.card_equiv e, x.property r]
  simp [h]

theorem card_words (m : ℕ) :
    Fintype.card (X m) * m.factorial ^ m = (m ^ 2).factorial := by
  rw [← card_box, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (xWord (m := m))),
    Fintype.card_sigma]
  simp [card_completions]

abbrev Band (m : ℕ) := Fin m → Box m
def IsSkeleton (x : Fin m → X m) : Prop := Transversal fun j ↦ (x j).val
abbrev Skeleton (m : ℕ) := {x : Fin m → X m // IsSkeleton x}
def skeletonCount (m : ℕ) := Fintype.card (Skeleton m)
def ValidBand (a : Band m) : Prop := Transversal fun j ↦ row (a j)
def bandCount (m : ℕ) := Fintype.card {a : Band m // ValidBand a}

abbrev BandFibre (x : Skeleton m) := ∀ j, {e : Box m // xWord e = x.val j}

def bandEquiv (m : ℕ) : {a : Band m // ValidBand a} ≃ Σ x : Skeleton m, BandFibre x where
  toFun a := ⟨⟨fun j ↦ xWord (a.val j), a.property⟩, fun j ↦ ⟨a.val j, rfl⟩⟩
  invFun p := ⟨fun j ↦ (p.2 j).val, by
    change IsSkeleton (fun j ↦ xWord (p.2 j).val)
    rw [show (fun j ↦ xWord (p.2 j).val) = p.1.val from funext fun j ↦ (p.2 j).property]
    exact p.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x, p⟩
    apply Sigma.ext (Subtype.ext (funext fun j ↦ (p j).property))
    exact Function.hfunext (by rfl) fun i j hij ↦ by
      obtain rfl := eq_of_heq hij
      exact Subtype.heq_iff_coe_eq (by simp [(p i).property]) |>.mpr rfl

theorem band_count (m : ℕ) :
    bandCount m = skeletonCount m * m.factorial ^ (m ^ 2) := by
  unfold bandCount skeletonCount
  rw [Fintype.card_congr (bandEquiv m), Fintype.card_sigma]
  simp [BandFibre, Fintype.card_pi, card_completions, ← pow_mul, sq]

/-- Shift the rows of a fixed box cyclically through the band. -/
theorem band_pos (m : ℕ) [NeZero m] : 0 < bandCount m := by
  let e : Box m := Fintype.equivOfCardEq (by simp [Symbol, Cell, sq])
  let a : Band m := fun j ↦ e.trans ((Equiv.addRight j).prodCongr (Equiv.refl _))
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨a, fun s i j h ↦ add_left_cancel (a := (e s).1) h⟩⟩

end
end
end Sudoku
