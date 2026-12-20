module

public import Sudoku.RectangleComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Allocations with nonconstant margins

An allocation to categories of sizes `d i` lifts to a bijection by ordering
each fibre independently. Use this once on each side of a block permanent
and once on the joint table.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section

variable {A I J : Type}
abbrev Slots (d : I → ℕ) := Σ i, Fin (d i)
def label {d : I → ℕ} (σ : A ≃ Slots d) := fun a ↦ (σ a).1
abbrev Orders (x : A → I) (d : I → ℕ) := (i : I) → {a // x a = i} ≃ Fin (d i)

def sort {d : I → ℕ} (σ : A ≃ Slots d) : Orders (label σ) d :=
  fun i ↦ {
    toFun := fun a ↦ cast (congrArg (fun j ↦ Fin (d j))
      (show (σ a.val).1 = i from a.property)) (σ a.val).2
    invFun := fun j ↦ ⟨σ.symm ⟨i,j⟩,by simp [label]⟩
    left_inv := by
      rintro ⟨a,rfl⟩
      exact Subtype.ext (σ.symm_apply_apply a)
    right_inv := by
      intro j
      dsimp
      exact eq_of_heq (by
        apply HEq.trans (cast_heq _ _)
        exact (Sigma.mk.inj (σ.apply_symm_apply ⟨i,j⟩)).2) }

def ordered (x : A → I) (d : I → ℕ) :
    {σ : A ≃ Slots d // label σ = x} ≃ Orders x d where
  toFun σ := σ.property ▸ sort σ.val
  invFun p := ⟨(sigmaFiberEquiv x).symm.trans (sigmaCongrRight p),rfl⟩
  left_inv := by
    rintro ⟨σ,rfl⟩
    apply Subtype.ext
    apply Equiv.ext
    intro a
    rfl
  right_inv := by
    intro p
    funext i
    apply Equiv.ext
    rintro ⟨a,rfl⟩
    rfl

variable [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]

def freq (x : A → I) (i : I) := Fintype.card {a // x a = i}
def fac (d : I → ℕ) : ℂ := ∏ i, ((d i).factorial : ℂ)

omit [DecidableEq I] in
theorem fac_ne (d : I → ℕ) : fac d ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem lift_card (x : A → I) (d : I → ℕ) :
    (Fintype.card {σ : A ≃ Slots d // label σ = x} : ℂ) =
      if freq x = d then fac d else 0 := by
  rw [Fintype.card_congr (ordered x d)]
  split
  · rename_i he
    have hc (i : I) : Fintype.card ({a // x a = i} ≃ Fin (d i)) = (d i).factorial := by
      have hi : Fintype.card {a // x a = i} = d i := congrFun he i
      let e : {a // x a = i} ≃ Fin (d i) :=
        Fintype.equivOfCardEq (hi.trans (Fintype.card_fin _).symm)
      rw [Fintype.card_equiv e,hi]
    simp [Orders,fac,Fintype.card_pi,hc]
  · rename_i hn
    rw [Fintype.card_eq_zero_iff.mpr
      (show IsEmpty (Orders x d) from ⟨fun p ↦ hn (funext fun i ↦
        (Fintype.card_congr (p i)).trans (Fintype.card_fin _))⟩),Nat.cast_zero]

theorem sum_labels (d : I → ℕ) (g : (A → I) → ℂ) :
    ∑ σ : A ≃ Slots d, g (label σ) =
      fac d * ∑ x, if freq x = d then g x else 0 := by
  rw [← Fintype.sum_fiberwise (fun σ : A ≃ Slots d ↦ label σ) (fun σ ↦ g (label σ)),mul_sum]
  apply sum_congr rfl
  intro x _
  trans ∑ _ : {σ : A ≃ Slots d // label σ = x}, g x
  · exact sum_congr rfl fun σ _ ↦ congrArg g σ.property
  rw [sum_const,card_univ,nsmul_eq_mul,lift_card]
  split <;> simp

theorem sum_frequency (d : I → ℕ) (hd : ∑ i, d i = Fintype.card A) :
    (∑ x : A → I, if freq x = d then (1 : ℂ) else 0) =
      (Fintype.card A).factorial / fac d := by
  let e : A ≃ Slots d := Fintype.equivOfCardEq (by simp [Slots,Fintype.card_sigma,hd])
  have he := sum_labels d (fun _ : A → I ↦ (1 : ℂ))
  rw [sum_const,card_univ,Fintype.card_equiv e,nsmul_eq_mul,mul_one] at he
  exact (eq_div_iff (fac_ne _)).mpr ((mul_comm _ _).trans he.symm)

variable [Fintype J] [DecidableEq J] {r : I → ℕ} {c : J → ℕ}

def block (a : A ≃ Slots r) (b : A ≃ Slots c) (z : I × J → ℂ) : Matrix A A ℂ :=
  Matrix.of fun t s ↦ z (label a s, label b t)

theorem block_lift (a : A ≃ Slots r) (b : A ≃ Slots c) (z : I × J → ℂ) :
    fac r * fac c * (∑ x : A → I, if freq x = r then
      (∑ y : A → J, if freq y = c then ∏ s, z (x s,y s) else 0) else 0) =
      (Fintype.card A).factorial * (block a b z).permanent := by
  let g (x : A → I) (y : A → J) := ∏ s, z (x s,y s)
  have he (u : A ≃ Slots r) :
      ∑ v : A ≃ Slots c, g (label u) (label v) = (block a b z).permanent := by
    let p := u.trans a.symm
    let e : Perm A ≃ (A ≃ Slots c) := Equiv.equivCongr p.symm b
    rw [← Equiv.sum_comp e,Matrix.permanent]
    apply sum_congr rfl
    intro σ _
    rw [← Equiv.prod_comp p]
    apply prod_congr rfl
    intro s _
    simp [block,label,e,p]
  have ht := sum_congr (s₁ := univ) rfl fun u _ ↦ he u
  rw [sum_const,card_univ,Fintype.card_equiv a,nsmul_eq_mul,
    sum_labels r (fun x ↦ ∑ v : A ≃ Slots c, g x (label v))] at ht
  rw [← ht, mul_assoc]
  apply congrArg (fac r * ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_labels c (g x)]
  split <;> simp [g]

end
end
end Sudoku.Rect
