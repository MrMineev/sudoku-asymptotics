module

public import Sudoku.RectangleGrid
public import Sudoku.Sampling
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Fintype

/-! # Stacks with prescribed exclusions -/

namespace Sudoku.Rect
@[expose] public section
open Function
open scoped Classical
noncomputable section
variable {m k h : ℕ}

def reference (m : ℕ) : Box m := Fintype.equivOfCardEq (by simp [Symbol, Cell, sq])

def forbidden (hh : h ≤ m) (p : Fin h × Fin m) :=
  (reference m).symm (Fin.castLE hh p.1,p.2)

theorem forbidden_inj (hh : h ≤ m) : Injective (forbidden hh) := by
  intro a b he
  have e := (reference m).symm.injective he
  exact Prod.ext (Fin.ext (congrArg (fun x : Cell m ↦ x.1.val) e))
    (congrArg (fun x : Cell m ↦ x.2) e)

def stackCard (k : ℕ) (f : Fin h × Fin m → Symbol m) :=
  Fintype.card {y : Fin k → X m // Admissible f y}

def U (m k h : ℕ) := if hh : h ≤ m then stackCard k (forbidden hh) else 0

theorem stacks_eq (hh : h ≤ m) (f : Fin h × Fin m → Symbol m) (hf : Injective f) :
    stackCard k f = U m k h := by
  obtain ⟨σ,he⟩ := Equiv.Perm.exists_extending_pair (forbidden hh) f (forbidden_inj hh) hf
  rw [U, dite_eq_left hh]
  unfold stackCard
  apply Fintype.card_congr
  exact {
    toFun := fun y ↦ ⟨fun i ↦ relabel σ (y.val i), fun s ↦ y.property.1 (σ s), fun i p ↦ by
      change (y.val i).val (σ (forbidden hh p)) ≠ p.2
      rw [he]; exact y.property.2 i p⟩
    invFun := fun y ↦ ⟨fun i ↦ relabel σ.symm (y.val i), fun s ↦ y.property.1 (σ.symm s),
      fun i p ↦ by
        change (y.val i).val (σ.symm (f p)) ≠ p.2
        rw [← he, Equiv.symm_apply_apply]; exact y.property.2 i p⟩
    left_inv := fun y ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun s ↦
      congrArg (y.val i).val (σ.apply_symm_apply s)))
    right_inv := fun y ↦ Subtype.ext (funext fun i ↦ Subtype.ext (funext fun s ↦
      congrArg (y.val i).val (σ.symm_apply_apply s))) }

theorem U_zero (m k : ℕ) : U m k 0 = T m k := by
  rw [U, dite_eq_left (Nat.zero_le _)]
  unfold stackCard T Lists
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) fun y ↦
    ⟨fun a ↦ a.1, fun a ↦ ⟨a, fun _ p ↦ Fin.elim0 p.1⟩⟩

theorem T_full (m : ℕ) : T m m = skeletonCount m :=
  Fintype.card_congr (Equiv.refl (Skeleton m))

theorem U_empty (hh : h ≤ m) : U m 0 h = 1 := by
  rw [U, dite_eq_left hh]
  have he : ∀ y : Fin 0 → X m, Admissible (forbidden hh) y :=
    fun _ ↦ ⟨fun _ i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  simp [stackCard, Fintype.card_subtype, he]

theorem T_empty (m : ℕ) : T m 0 = 1 := (U_zero m 0).symm.trans (U_empty (Nat.zero_le m))

theorem T_pos (hk : k ≤ m) [NeZero m] : 0 < T m k := by
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Skeleton m) from skeleton_pos m)
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨fun i ↦ y.val (Fin.castLE hk i), fun s i j he ↦
    Fin.ext (congrArg (fun x : Fin m ↦ x.val) (y.property s he))⟩⟩

theorem U_pos (hh : h ≤ m) (hk : k ≤ m) (hl : h = 0 ∨ k < m) [NeZero m] :
    0 < U m k h := by
  rcases hl with rfl | hl
  · rw [U_zero]; exact T_pos hk
  rw [U, dite_eq_left hh]
  unfold stackCard
  let v : Fin k → Fin m := fun i ↦ ⟨i.val+1,by omega⟩
  let e (i : Fin k) : Box m :=
    (reference m).trans ((Equiv.refl _).prodCongr (Equiv.addRight (v i)))
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨fun i ↦ yWord (e i), ?_, ?_⟩⟩
  · intro s i j he
    have hv : v i = v j := add_left_cancel (a := (reference m s).2) he
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val hv))
  · intro i p he
    change (reference m ((reference m).symm (Fin.castLE hh p.1,p.2))).2 + v i = p.2 at he
    rw [Equiv.apply_symm_apply] at he
    have hv : v i = 0 := add_left_cancel (a := p.2) (he.trans (add_zero _).symm)
    exact Nat.succ_ne_zero _ (congrArg Fin.val hv)

end
end
end Sudoku.Rect
