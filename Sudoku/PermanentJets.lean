module

public import Sudoku.MarkedPerm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp

/-! # Mixed derivatives of both normalized permanents at the all-ones matrix -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {m n d : ℕ}

def liftFibers (b : I → J) (t : Fin n → J) :
    {p // liftsTo b t p} ≃ ((j : J) → {i // t i = j} ↪ {x // b x = j}) where
  toFun p j :=
    { toFun := fun i ↦ ⟨p.val i.val,(congrFun p.property.2 i.val).trans i.property⟩
      inj' := fun _ _ h ↦ Subtype.ext (p.property.1 (congrArg Subtype.val h)) }
  invFun f := by
    refine ⟨fun i ↦ (f (t i) ⟨i,rfl⟩).val,?_,funext fun i ↦ (f (t i) ⟨i,rfl⟩).property⟩
    intro i k h
    have he : t i = t k := (f (t i) ⟨i,rfl⟩).property.symm.trans
      ((congrArg b h).trans (f (t k) ⟨k,rfl⟩).property)
    have hh : (f (t i) ⟨i,rfl⟩).val = (f (t k) ⟨i,he⟩).val := by
      generalize t k = j at he ⊢
      subst j
      rfl
    exact congrArg Subtype.val ((f (t k)).injective (Subtype.ext (hh.symm.trans h)))
  left_inv _ := rfl
  right_inv f := by
    funext j
    apply Function.Embedding.ext
    rintro ⟨i,rfl⟩
    rfl

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def marginProduct (r : J → ℕ) (t : Fin n → J) : ℂ :=
  ∏ j, ((r j).descFactorial (multiplicityAt t j) : ℂ)

def marginFactor (d : ℕ) (t : Fin n → J) : ℂ :=
  ∏ j, (d.descFactorial (multiplicityAt t j) : ℂ)

omit [DecidableEq I] in
theorem liftCount_product (b : I → J) {r : J → ℕ} (hb : ∀ j, Fintype.card {x // b x = j} = r j)
    (t : Fin n → J) : liftCount b t = marginProduct r t := by
  rw [liftCount,sum_boole,← Fintype.card_subtype,Fintype.card_congr (liftFibers b t),
    Fintype.card_pi,Nat.cast_prod]
  apply prod_congr rfl
  intro j _
  rw [Fintype.card_embedding_eq,hb,Fintype.card_subtype]
  rfl

omit [DecidableEq I] in
theorem liftCount_eq (b : I → J) (hb : ∀ j, Fintype.card {x // b x = j} = d)
    (t : Fin n → J) : liftCount b t = marginFactor d t :=
  liftCount_product b (r := fun _ ↦ d) hb t

def matchingJet (d : ℕ) (t : Fin n → J × J) : ℂ :=
  marginFactor d (Prod.fst ∘ t) * marginFactor d (Prod.snd ∘ t) /
    (Fintype.card J * d).descFactorial n

theorem normalized_jet_with {K : Type} [Fintype K] [DecidableEq K]
    (b : I → J) (c : I → K) {r : J → ℕ} {s : K → ℕ}
    (hb : ∀ j, Fintype.card {x // b x = j} = r j)
    (hc : ∀ j, Fintype.card {x // c x = j} = s j)
    (hn : n ≤ Fintype.card I) (t : Fin n → J × K) :
    mixedJet (fun z ↦ permSumWith b c z / (Fintype.card I).factorial) t =
      marginProduct r (Prod.fst ∘ t) * marginProduct s (Prod.snd ∘ t) /
        (Fintype.card I).descFactorial n := by
  have hd : ContDiff ℂ n (permSumWith b c) :=
    ContDiff.sum fun σ _ ↦ marked_smooth univ (fun i ↦ (b i,c (σ i))) n
  have he : (fun z ↦ permSumWith b c z / (Fintype.card I).factorial) =
      ((Fintype.card I).factorial : ℂ)⁻¹ • permSumWith b c := by
    ext z
    simp [div_eq_inv_mul]
  rw [he,mixedJet,iteratedFDeriv_const_smul_apply hd.contDiffAt,_root_.smul_apply,smul_eq_mul]
  change _ * mixedJet (permSumWith b c) t = _
  rw [permSumWith_jet,liftCount_product b hb,liftCount_product c hc,
    ← Nat.factorial_mul_descFactorial hn,Nat.cast_mul]
  have hnz : ((Fintype.card I - n).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdz : ((Fintype.card I).descFactorial n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
  field_simp

theorem normalized_jet (b : I → J) (hb : ∀ j, Fintype.card {x // b x = j} = d)
    (hI : Fintype.card I = Fintype.card J * d) (hn : n ≤ Fintype.card I)
    (t : Fin n → J × J) :
    mixedJet (fun z ↦ permSum b z / (Fintype.card I).factorial) t = matchingJet d t := by
  rw [matchingJet,← hI]
  exact normalized_jet_with b b (r := fun _ ↦ d) (s := fun _ ↦ d) hb hb hn t

theorem small_jet (hn : n ≤ m) (t : Fin n → Cell m) :
    mixedJet (fun z ↦ (permMatrix (1 + z)).permanent / m.factorial) t =
      matchingJet 1 t := by
  change mixedJet (fun z ↦ permSum (id : Fin m → Fin m) z / m.factorial) t = _
  simpa only [Fintype.card_fin] using normalized_jet (id : Fin m → Fin m)
    (d := 1) (by simp) (by simp) (by simpa using hn) t

theorem large_jet (hn : n ≤ m ^ 3) (t : Fin n → Cell m) :
    mixedJet (fun z ↦ blockAverage (1 + z)) t = matchingJet (m^2) t := by
  have hb (j : Fin m) : Fintype.card {x : Slots m // x.1 = j} = m^2 := by
    let e : {x : Slots m // x.1 = j} ≃ Symbol m :=
      { toFun := fun x ↦ x.val.2
        invFun := fun a ↦ ⟨(j,a),rfl⟩
        left_inv := fun x ↦ Subtype.ext (Prod.ext x.property.symm rfl)
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e,Fintype.card_fin]
  change mixedJet (fun z ↦ permSum (Prod.fst : Slots m → Fin m) z / (m^3).factorial) t = _
  simpa only [card_slots] using normalized_jet (Prod.fst : Slots m → Fin m)
    hb (by rw [card_slots,Fintype.card_fin,pow_succ']) (by rwa [card_slots]) t

end
end
end Sudoku.Mesh
