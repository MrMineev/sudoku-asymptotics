module

public import Sudoku.Dependence
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Positivity

/-! # Labelled Sudoku rectangles: complete boxes and the last strip

Rows are indexed by `k` complete bands and `h` further rows. Full boxes and
individual rows of the last strip are encoded by inverse bijections.
-/

namespace Sudoku.Rect
@[expose] public section
open Function
open scoped Classical
noncomputable section
variable {m k h : ℕ}

abbrev Rows (m k h : ℕ) := (Fin k × Fin m) ⊕ Fin h
abbrev Grid (m k h : ℕ) := Rows m k h → Cell m → Symbol m

def Valid (A : Grid m k h) : Prop :=
  (∀ i, Injective (A i)) ∧
  (∀ c, Injective fun i ↦ A i c) ∧
  (∀ i j, Injective fun p : Cell m ↦ A (.inl (i,p.1)) (j,p.2)) ∧
  (∀ j, Injective fun p : Fin h × Fin m ↦ A (.inr p.1) (j,p.2))

def count (m k h : ℕ) := Fintype.card {A : Grid m k h // Valid A}

abbrev Top (m k : ℕ) := Fin k → Band m
abbrev Strip (m h : ℕ) := Fin h → Box m
abbrev ListOK (y : Fin k → X m) := ∀ s, Injective fun i ↦ (y i).val s
abbrev Lists (m k : ℕ) := {y : Fin k → X m // ListOK y}
def T (m k : ℕ) := Fintype.card (Lists m k)

def StripOK (b : Strip m h) := ListOK (fun r ↦ xWord (b r))
abbrev Bottom (m h : ℕ) := {b : Strip m h // StripOK b}

def selected (b : Strip m h) (j : Fin m) (p : Fin h × Fin m) :=
  (b p.1).symm (j,p.2)

theorem strip_iff (b : Strip m h) : StripOK b ↔ ∀ j, Injective (selected b j) := by
  constructor
  · rintro hb j ⟨r,c⟩ ⟨t,d⟩ he
    change (b r).symm (j,c) = (b t).symm (j,d) at he
    have hr : r = t := by
      apply hb ((b r).symm (j,c))
      change (b r ((b r).symm (j,c))).1 = (b t ((b r).symm (j,c))).1
      rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
    subst t
    exact congrArg (Prod.mk r) (congrArg Prod.snd ((b r).symm.injective he))
  · intro hb s r t he
    change (b r s).1 = (b t s).1 at he
    exact congrArg Prod.fst (hb (b r s).1 (a₁ := (r,(b r s).2)) (a₂ := (t,(b t s).2))
      (by simp only [selected, Prod.mk.eta, Equiv.symm_apply_apply]; rw [he]; simp))

def Admissible (f : Fin h × Fin m → Symbol m) (y : Fin k → X m) :=
  ListOK y ∧ ∀ i p, (y i).val (f p) ≠ p.2

def Good (a : Top m k) (b : Strip m h) :=
  (∀ i, ValidBand (a i)) ∧ (∀ j, Admissible (selected b j) fun i ↦ yWord (a i j))

def grid (a : Top m k) (b : Strip m h) : Grid m k h :=
  Sum.elim (fun i p ↦ (a i.1 p.1).symm (i.2,p.2)) fun r ↦ (b r).symm

theorem grid_valid (a : Top m k) (b : Strip m h) :
    Valid (grid a b) ↔ StripOK b ∧ Good a b := by
  constructor
  · rintro ⟨hr,hc,-,hs⟩
    refine ⟨(strip_iff b).mpr hs, ?_, fun j ↦ ⟨?_,?_⟩⟩
    · intro i s j l he
      change (a i j s).1 = (a i l s).1 at he
      have eq : (a i j).symm (a i j s) = (a i l).symm ((a i j s).1,(a i l s).2) := by
        rw [he, Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg Prod.fst (hr (.inl (i,(a i j s).1)) (a₁ := (j,(a i j s).2))
        (a₂ := (l,(a i l s).2)) eq)
    · intro s i l he
      change (a i j s).2 = (a l j s).2 at he
      have eq : (a i j).symm (a i j s) = (a l j).symm ((a l j s).1,(a i j s).2) := by
        rw [he, Prod.mk.eta, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg Prod.fst (Sum.inl.inj (hc (j,(a i j s).2)
        (a₁ := .inl (i,(a i j s).1)) (a₂ := .inl (l,(a l j s).1)) eq))
    · rintro i ⟨r,c⟩ he
      let s := selected b j (r,c)
      change (a i j s).2 = c at he
      have eq : (a i j).symm ((a i j s).1,c) = s := by rw [← he]; simp
      exact Sum.inl_ne_inr (hc (j,c) (a₁ := .inl (i,(a i j s).1)) (a₂ := .inr r) eq)
  · rintro ⟨hs,hr,hc⟩
    have sep (i : Fin k) (r j c : Fin m) (t : Fin h)
        (he : (a i j).symm (r,c) = (b t).symm (j,c)) : False := by
      apply (hc j).2 i (t,c)
      change (a i j ((b t).symm (j,c))).2 = c
      rw [← he, Equiv.apply_symm_apply]
    refine ⟨?_, ?_, fun i j ↦ (a i j).symm.injective, (strip_iff b).mp hs⟩
    · rintro (⟨i,r⟩|t)
      · rintro ⟨j,c⟩ ⟨l,d⟩ he
        change (a i j).symm (r,c) = (a i l).symm (r,d) at he
        have hj : j = l := by
          apply hr i ((a i j).symm (r,c))
          change (a i j ((a i j).symm (r,c))).1 = (a i l ((a i j).symm (r,c))).1
          rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
        subst l
        exact congrArg (Prod.mk j) (congrArg Prod.snd ((a i j).symm.injective he))
      · exact (b t).symm.injective
    · rintro ⟨j,c⟩ (⟨i,r⟩|t) (⟨l,d⟩|u) he
      · change (a i j).symm (r,c) = (a l j).symm (d,c) at he
        have hi : i = l := by
          apply (hc j).1 ((a i j).symm (r,c))
          change (a i j ((a i j).symm (r,c))).2 = (a l j ((a i j).symm (r,c))).2
          rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
        subst l
        exact congrArg Sum.inl (Prod.ext rfl (congrArg Prod.fst ((a i j).symm.injective he)))
      · exact (sep i r j c u he).elim
      · exact (sep l d j c t he.symm).elim
      · exact congrArg Sum.inr (congrArg Prod.fst ((strip_iff b).mp hs j
          (a₁ := (t,c)) (a₂ := (u,c)) he))

def fillings (m k h : ℕ) :
    (Σ b : Bottom m h, {a : Top m k // Good a b.val}) ≃ {A : Grid m k h // Valid A} := by
  refine Equiv.ofBijective (fun x ↦ ⟨grid x.2.val x.1.val,
    (grid_valid _ _).mpr ⟨x.1.property,x.2.property⟩⟩) ⟨?_,?_⟩
  · rintro ⟨b,a⟩ ⟨d,c⟩ h
    have he : grid a.val b.val = grid c.val d.val := congrArg Subtype.val h
    have eq : b = d := by
      apply Subtype.ext
      funext r
      exact congrArg Equiv.symm (show (b.val r).symm = (d.val r).symm from
        Equiv.ext fun p ↦ congrFun (congrFun he (.inr r)) p)
    subst d
    apply congrArg (Sigma.mk b)
    apply Subtype.ext
    funext i j
    exact congrArg Equiv.symm (show (a.val i j).symm = (c.val i j).symm from
      Equiv.ext fun p ↦ congrFun (congrFun he (.inl (i,p.1))) (j,p.2))
  · intro A
    let a : Top m k := fun i j ↦ (Equiv.ofBijective
      (fun p : Cell m ↦ A.val (.inl (i,p.1)) (j,p.2))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨A.property.2.2.1 i j, by simp [Cell,Symbol,sq]⟩)).symm
    let b : Strip m h := fun r ↦ (Equiv.ofBijective (A.val (.inr r))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨A.property.1 _, by simp [Cell,Symbol,sq]⟩)).symm
    have he : grid a b = A.val := by funext i j; cases i <;> rfl
    have hv := (grid_valid a b).mp (he.symm ▸ A.property)
    exact ⟨⟨⟨b,hv.1⟩,a,hv.2⟩,Subtype.ext he⟩

theorem count_eq (m k h : ℕ) :
    count m k h = ∑ b : Bottom m h, Fintype.card {a : Top m k // Good a b.val} := by
  rw [count, ← Fintype.card_congr (fillings m k h), Fintype.card_sigma]

theorem bottom_card (m h : ℕ) :
    Fintype.card (Bottom m h) = T m h * m.factorial ^ (m*h) := by
  let e : Bottom m h ≃ Σ x : Lists m h, ∀ r, {b : Box m // xWord b = x.val r} :=
    { toFun := fun a ↦ ⟨⟨fun r ↦ xWord (a.val r),a.property⟩,fun r ↦ ⟨a.val r,rfl⟩⟩
      invFun := fun x ↦ ⟨fun r ↦ (x.2 r).val, by
        change ListOK fun r ↦ xWord (x.2 r).val
        rw [show (fun r ↦ xWord (x.2 r).val) = x.1.val from funext fun r ↦ (x.2 r).property]
        exact x.1.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨x,p⟩
        apply Sigma.ext (Subtype.ext (funext fun r ↦ (p r).property))
        exact Function.hfunext (by rfl) fun i j hij ↦ by
          obtain rfl := eq_of_heq hij
          exact Subtype.heq_iff_coe_eq (by simp [(p i).property]) |>.mpr rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [T, Fintype.card_pi, card_completions, ← pow_mul]

end
end
end Sudoku.Rect
