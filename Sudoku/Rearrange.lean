module

public import Sudoku.FixedPatterns
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic.FieldSimp

/-! # Summing all rearrangements of a mixed derivative -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section
variable {J : Type} [DecidableEq J] {n m : ℕ}

theorem multiplicity_perm (t : Fin n → J) (σ : Perm (Fin n)) :
    multiplicityAt (t ∘ σ) = multiplicityAt t := by
  funext j
  simpa only [List.count_ofFn,multiplicityAt] using (σ.ofFn_comp_perm t).count_eq j

omit [DecidableEq J] in
theorem mixedJet_perm [Fintype J] {f : (J → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (t : Fin n → J) (σ : Perm (Fin n)) : mixedJet f (t ∘ σ) = mixedJet f t :=
  hf.contDiffAt.iteratedFDeriv_comp_perm (fun i ↦ Pi.single (t i) 1) σ

theorem wordTerm_perm (hm : 0 < m) (hn : n ≤ m) (r : ℕ)
    (t : Fin n → Cell m) (σ : Perm (Fin n)) :
    wordTerm m r (t ∘ σ) = wordTerm m r t := by
  simp only [wordTerm,← mixed_word hm hn,
    countProduct_tuple (a := exactMoment m) rfl,multiplicity_perm]
  rw [mixedJet_perm (logPower_analytic hm _)]

variable [Fintype J]

def orderFactor (t : Fin n → J) : ℂ :=
  ∏ j, ((multiplicityAt t j).factorial : ℂ)

theorem perm_fiber (t s : Fin n → J) :
    (∑ σ : Perm (Fin n), if t ∘ σ = s then (1:ℂ) else 0) =
      if multiplicityAt s = multiplicityAt t then orderFactor t else 0 := by
  by_cases h : multiplicityAt s = multiplicityAt t
  · rw [ite_eq_left h]
    let e : {σ : Perm (Fin n) // t ∘ σ = s} ≃ {p // liftsTo t s p} :=
      { toFun := fun σ ↦ ⟨σ.val,σ.val.injective,σ.property⟩
        invFun := fun p ↦ ⟨ofBijective p.val
          ⟨p.property.1,Finite.surjective_of_injective p.property.1⟩,p.property.2⟩
        left_inv := fun _ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
        right_inv := fun _ ↦ rfl }
    rw [sum_boole,← Fintype.card_subtype,Fintype.card_congr (e.trans (liftFibers t s)),
      Fintype.card_pi,Nat.cast_prod,orderFactor]
    apply prod_congr rfl
    intro j _
    rw [Fintype.card_embedding_eq,Fintype.card_subtype,Fintype.card_subtype]
    change ((Nat.descFactorial (multiplicityAt t j) (multiplicityAt s j) : ℕ) : ℂ) = _
    rw [h,Nat.descFactorial_self]
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro σ _
  rw [ite_eq_right (show t ∘ σ ≠ s from fun he ↦ h (he ▸ multiplicity_perm t σ))]

theorem sum_rearrangements (t : Fin n → J) (f : (Fin n → J) → ℂ)
    (hf : ∀ σ : Perm (Fin n), f (t ∘ σ) = f t) :
    (∑ s with multiplicityAt s = multiplicityAt t, f s) =
      (n.factorial : ℂ) / orderFactor t * f t := by
  have hp : orderFactor t ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_eq_mul_div,eq_div_iff hp,sum_mul,sum_filter]
  calc
    _ = ∑ s, (∑ σ : Perm (Fin n), if t ∘ σ = s then (1:ℂ) else 0) * f s := by
      apply sum_congr rfl
      intro s _
      rw [perm_fiber,ite_mul,mul_comm (f s),zero_mul]
    _ = _ := by
      simp_rw [sum_mul,ite_mul,one_mul,zero_mul]
      rw [sum_comm]
      simp [hf,Fintype.card_perm]

end
end
end Sudoku.Mesh
