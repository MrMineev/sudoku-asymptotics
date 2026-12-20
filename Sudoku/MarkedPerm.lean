module

public import Sudoku.MarkedProduct
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Ring

/-! # Completing a partial matching after marking permanent factors -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {n : ℕ}

theorem permutation_extensions (p q : Fin n → I) (hp : Function.Injective p)
    (hq : Function.Injective q) :
    (∑ σ : Perm I, if σ ∘ p = q then (1:ℂ) else 0) =
      ((Fintype.card I - n).factorial : ℂ) := by
  let a := Equiv.ofInjective p hp
  let b := Equiv.ofInjective q hq
  let e := a.symm.trans b
  have he (σ : Perm I) : σ ∘ p = q ↔ ∀ x : Set.range p, σ x.val = (e x).val := by
    rw [← a.forall_congr_right]
    simp only [e,trans_apply,symm_apply_apply,funext_iff]
    rfl
  have ha : Fintype.card ↥((Set.range p)ᶜ) = Fintype.card I - n := by
    rw [Fintype.card_compl_set,← Fintype.card_congr a,Fintype.card_fin]
  have hb : Fintype.card ↥((Set.range q)ᶜ) = Fintype.card I - n := by
    rw [Fintype.card_compl_set,← Fintype.card_congr b,Fintype.card_fin]
  have ec : ↥((Set.range p)ᶜ) ≃ ↥((Set.range q)ᶜ) := Fintype.equivOfCardEq (ha.trans hb.symm)
  rw [sum_boole,← Fintype.card_subtype,Fintype.card_congr
    ((Equiv.subtypeEquivRight he).trans (Equiv.Set.compl e)),Fintype.card_equiv ec,ha]

def liftsTo (b : I → J) (t : Fin n → J) (p : Fin n → I) :=
  Function.Injective p ∧ b ∘ p = t

def liftCount (b : I → J) (t : Fin n → J) :=
  ∑ p : Fin n → I, if liftsTo b t p then (1:ℂ) else 0

omit [Fintype J] in
private theorem two_marks {K : Type} (b : I → J) (c : I → K)
    (t : Fin n → J × K) (σ : Perm I) (p : Fin n → I) :
    (if marks univ (fun i ↦ (b i,c (σ i))) t p then (1:ℂ) else 0) =
      ∑ q : Fin n → I, (if liftsTo b (Prod.fst ∘ t) p then (1:ℂ) else 0) *
        (if liftsTo c (Prod.snd ∘ t) q then (1:ℂ) else 0) * (if σ ∘ p = q then 1 else 0) := by
  rw [sum_eq_single (σ ∘ p)]
  · have he : marks univ (fun i ↦ (b i,c (σ i))) t p ↔
        liftsTo b (Prod.fst ∘ t) p ∧ liftsTo c (Prod.snd ∘ t) (σ ∘ p) := by
      simp only [marks,liftsTo,mem_univ,true_and,Prod.ext_iff,forall_and,funext_iff,
        Function.comp_apply]
      exact ⟨fun h ↦ ⟨⟨h.1,h.2.1⟩,σ.injective.comp h.1,h.2.2⟩,
        fun h ↦ ⟨h.1.1,h.1.2,h.2.2⟩⟩
    simp only [he,ite_and,ite_true,mul_one,ite_mul,one_mul,zero_mul]
  · intro q _ h
    rw [ite_eq_right (Ne.symm h),mul_zero]
  · simp

def permSumWith {K : Type} (b : I → J) (c : I → K) (z : J × K → ℂ) :=
  ∑ σ : Perm I, markedProduct univ (fun i ↦ (b i,c (σ i))) z

theorem permSumWith_jet {K : Type} [Fintype K] (b : I → J) (c : I → K) (t : Fin n → J × K) :
    mixedJet (permSumWith b c) t =
      liftCount b (Prod.fst ∘ t) * liftCount c (Prod.snd ∘ t) *
      ((Fintype.card I - n).factorial : ℂ) := by
  unfold mixedJet permSumWith
  rw [iteratedFDeriv_sum (fun σ _ ↦ marked_smooth univ (fun i ↦ (b i,c (σ i))) n),
    Finset.sum_apply,_root_.sum_apply]
  change (∑ σ : Perm I, mixedJet (markedProduct univ (fun i ↦ (b i,c (σ i)))) t) = _
  simp_rw [marked_jet,two_marks]
  rw [sum_comm,liftCount,sum_mul,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [sum_comm,liftCount,mul_sum,sum_mul]
  apply sum_congr rfl
  intro q _
  rw [← mul_sum]
  by_cases hp : liftsTo b (Prod.fst ∘ t) p
  · by_cases hq : liftsTo c (Prod.snd ∘ t) q
    · rw [permutation_extensions p q hp.1 hq.1]
    simp [hq]
  simp [hp]

def permSum (b : I → J) := permSumWith b b

theorem permSum_jet (b : I → J) (t : Fin n → J × J) :
    mixedJet (permSum b) t =
      liftCount b (Prod.fst ∘ t) * liftCount b (Prod.snd ∘ t) *
      ((Fintype.card I - n).factorial : ℂ) :=
  permSumWith_jet b b t

end
end
end Sudoku.Mesh
