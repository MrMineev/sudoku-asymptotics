module

public import Sudoku.Sampling
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith

/-! # Two disjoint differences detect every nonconstant partition observable

If a first difference is unchanged by all swaps away from its two
positions, it depends only on the two letters there. But exchanging these
letters globally preserves the observable and negates the difference.
-/

namespace Sudoku.SymbolAction
@[expose] public section
open Equiv Equiv.Perm
open scoped Classical
noncomputable section
variable {m : ℕ}

def act (σ : Perm (Symbol m)) : Perm (X m) where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv x := Subtype.ext (funext fun i ↦ congrArg x.val (σ.apply_symm_apply i))
  right_inv x := Subtype.ext (funext fun i ↦ congrArg x.val (σ.symm_apply_apply i))

theorem act_mul (σ τ : Perm (Symbol m)) (x : X m) : act (σ*τ) x = act τ (act σ x) := rfl

theorem act_swap (a b : Symbol m) (x : X m) :
    act (swap a b) (act (swap a b) x) = x :=
  Subtype.ext (funext fun i ↦ congrArg x.val (swap_apply_self a b i))

def letters (π : Perm (Fin m)) (x : X m) : X m :=
  ⟨π ∘ x.val,fun r ↦ by
    let e : Fibre (π ∘ x.val) r ≃ Fibre x.val (π.symm r) :=
      (Equiv.refl _).subtypeEquiv fun i ↦ π.eq_symm_apply.symm
    exact (Fintype.card_congr e).trans (x.property _)⟩

def Anonymous (f : X m → ℝ) : Prop := ∀ π x, f (letters π x) = f x

theorem only_two {a b : Symbol m} {g : X m → ℝ}
    (h : ∀ c d, [a,b,c,d].Nodup → ∀ x, g (act (swap c d) x) = g x)
    (hab : a ≠ b) {x y : X m} (ha : x.val a = y.val a) (hb : x.val b = y.val b) :
    g x = g y := by
  have fix (σ : Perm (Symbol m)) (hσ : σ a = a) (hτ : σ b = b) :
      ∀ z, g (act σ z) = g z := by
    induction σ using (measure (fun σ : Perm (Symbol m) ↦ σ.support.card)).wf.induction with
    | h σ ih =>
      by_cases he : ∀ i, σ i = i
      · rw [show σ = 1 from Perm.ext he]
        intro z
        rfl
      push Not at he
      obtain ⟨c,hc⟩ := he
      have hn : [a,b,c,σ c].Nodup := by
        have hca : c ≠ a := by rintro rfl; contradiction
        have hcb : c ≠ b := by rintro rfl; contradiction
        have hsa : σ c ≠ a := fun h' ↦ hca (σ.injective (h'.trans hσ.symm))
        have hsb : σ c ≠ b := fun h' ↦ hcb (σ.injective (h'.trans hτ.symm))
        simp [hab,hca.symm,hcb.symm,hsa.symm,hsb.symm,Ne.symm hc]
      have hd := disjoint_swap_swap hn
      have hsa := hd (x := a) |>.resolve_left (by simp [hab.symm])
      have hsb := hd (x := b) |>.resolve_left (by simp [hab])
      intro z
      have hi := ih (swap c (σ c) * σ) (card_support_swap_mul hc)
        (by rw [Perm.mul_apply,hσ,hsa]) (by rw [Perm.mul_apply,hτ,hsb]) (act (swap c (σ c)) z)
      rw [act_mul,act_swap,h c (σ c) hn] at hi
      exact hi
  obtain ⟨σ,hσ⟩ := relabel_transitive x y
  have change_one (τ : Perm (Symbol m)) (hτ : relabel τ x = y) (i : Symbol m)
      (hi : x.val i = y.val i) : relabel (swap i (τ i) * τ) x = y := by
    have hi' : x.val (τ i) = x.val i := (congrArg (fun z : X m ↦ z.val i) hτ).trans hi.symm
    rw [← hτ]
    apply Subtype.ext
    funext k
    change x.val (swap i (τ i) (τ k)) = x.val (τ k)
    rw [swap_apply_def]
    split_ifs <;> grind
  let τ := swap a (σ a) * σ
  have hτ : relabel τ x = y := change_one σ hσ a ha
  have hta : τ a = a := by simp [τ]
  have htb : a ≠ τ b := fun h' ↦ hab (τ.injective (hta.trans h'))
  have hh := fix (swap b (τ b) * τ)
    (by rw [Perm.mul_apply,hta,swap_apply_of_ne_of_ne hab htb]) (by simp) x
  exact hh.symm.trans (congrArg g (change_one τ hτ b hb))

def diff (a b : Symbol m) (f : X m → ℝ) (x : X m) := f (act (swap a b) x) - f x

theorem mixed_swaps {f : X m → ℝ} (hf : Anonymous f) {x y : X m} (hn : f x ≠ f y) :
    ∃ a b c d, [a,b,c,d].Nodup ∧ ∃ z, diff c d (diff a b f) z ≠ 0 := by
  by_contra! h
  have hs (a b : Symbol m) (hab : a ≠ b) (z : X m) : f (act (swap a b) z) = f z := by
    let π := swap (z.val a) (z.val b)
    have he := only_two (g := diff a b f)
      (fun c d hd t ↦ sub_eq_zero.mp (h a b c d hd t)) hab
      (x := z) (y := letters π (act (swap a b) z))
      (by change _ = π (z.val (swap a b a)); simp [π])
      (by change _ = π (z.val (swap a b b)); simp [π])
    have hu : act (swap a b) (letters π (act (swap a b) z)) = letters π z :=
      congrArg (letters π) (act_swap a b z)
    rw [diff,diff,hu,hf π,hf π] at he
    linarith
  apply hn
  clear hn
  obtain ⟨σ,rfl⟩ := relabel_transitive x y
  change f x = f (act σ x)
  induction σ using swap_induction_on' with
  | one => rfl
  | mul_swap σ a b hne ih => rw [act_mul,hs a b hne,ih]

end
end
end Sudoku.SymbolAction
