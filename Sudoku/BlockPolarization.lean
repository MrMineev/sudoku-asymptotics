module

public import Sudoku.UnitaryIdentity
public import Sudoku.Rearrange
import Mathlib.Algebra.MvPolynomial.Basic

/-! # Polarization for products of symmetric tensors -/

namespace Sudoku.Compression
@[expose] public section
open Finset Equiv Equiv.Perm Mesh
open scoped Classical
noncomputable section
variable {m : ℕ} {J : Type} [Fintype J] [DecidableEq J]

theorem frequency_zero (a : Word m → Symbol m → J) (f : Word m → ℂ)
    (h : ∀ z : J → ℂ, ∑ x, f x * ∏ i, z (a x i) = 0) (y : Word m) :
    ∑ x with multiplicityAt (a x) = multiplicityAt (a y), f x = 0 := by
  let d := fun x ↦ Finsupp.equivFunOnFinite.symm (multiplicityAt (a x))
  have he (x) (z : J → ℂ) : MvPolynomial.eval z (MvPolynomial.monomial (d x) (f x)) =
      f x * ∏ i, z (a x i) := by
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun i ↦ pow_zero (z i)),
      ← prod_fiberwise univ (a x) (fun i ↦ z (a x i))]
    congr 1
    apply prod_congr rfl
    intro j _
    change z j ^ (univ.filter fun i ↦ a x i = j).card = _
    rw [← prod_const]
    exact prod_congr rfl fun _ hi ↦ congrArg z (mem_filter.mp hi).2.symm
  have hp : ∑ x, MvPolynomial.monomial (d x) (f x) = 0 := by
    apply MvPolynomial.funext
    intro z
    simp only [map_sum,he,map_zero,h z]
  have hc := congrArg (fun p : MvPolynomial J ℂ ↦ p.coeff (d y)) hp
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero,d,Equiv.apply_eq_iff_eq] at hc
  rw [sum_filter]
  exact hc.trans rfl

theorem rearrange {a b : Symbol m → J} (he : multiplicityAt a = multiplicityAt b) :
    ∃ σ : Perm (Symbol m), a ∘ σ = b := by
  by_contra! h
  have hu := perm_fiber a b
  simp only [h,ite_false,sum_const_zero,he,ite_true] at hu
  exact (prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (show orderFactor a = 0 from hu.symm)

omit [Fintype J] [DecidableEq J] in
theorem label_fixed (l : Symbol m → J) (v : Word m → ℂ)
    (h : ∀ i j, l i = l j → ∀ x, v (x ∘ swap i j) = v x)
    (σ : Perm (Symbol m)) (hσ : ∀ i, l (σ i) = l i) :
    ∀ x, v (x ∘ σ) = v x := by
  induction σ using (measure (fun σ : Perm (Symbol m) ↦ σ.support.card)).wf.induction with
  | h σ ih =>
    by_cases he : ∀ i, σ i = i
    · rw [show σ = 1 from Perm.ext he]
      exact fun _ ↦ rfl
    push Not at he
    obtain ⟨a,ha⟩ := he
    have hf (i) : l ((swap a (σ a) * σ) i) = l i := by
      rw [← hσ i]
      change l (swap a (σ a) (σ i)) = _
      generalize σ i = j
      rw [swap_apply_def]
      split_ifs with h₁ h₂
      · rw [h₁,hσ]
      · rw [h₂,hσ]
      rfl
    intro x
    have hx := ih _ (card_support_swap_mul ha) hf (x ∘ swap a (σ a))
    rw [h a _ (hσ a).symm] at hx
    have he : (x ∘ swap a (σ a)) ∘ ⇑(swap a (σ a) * σ) = x ∘ σ := by
      funext i
      simp
    rwa [he] at hx

theorem polarization (l : Symbol m → J) (f v : Word m → ℂ)
    (h : ∀ i j, l i = l j → ∀ x, v (x ∘ swap i j) = v x)
    (hz : ∀ z : J → Fin m → ℂ, ∑ x, f x * ∏ i, z (l i) (x i) = 0) :
    ∑ x, f x * v x = 0 := by
  let a := fun (x : Word m) (i : Symbol m) ↦ (l i,x i)
  let d := fun x ↦ multiplicityAt (a x)
  rw [← sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem d hx)]
  apply sum_eq_zero
  rintro _ hy
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  have he : ∑ x with d x = d y, f x = 0 :=
    frequency_zero a f (fun z ↦ hz (fun j i ↦ z (j,i))) y
  rw [← zero_mul (v y),← he,sum_mul]
  apply sum_congr rfl
  intro x hx
  obtain ⟨σ,hσ⟩ := rearrange (a := a y) (b := a x) (mem_filter.mp hx).2.symm
  have hl (i) : l (σ i) = l i := congrArg Prod.fst (congrFun hσ i)
  have hv : y ∘ σ = x := funext fun i ↦ congrArg Prod.snd (congrFun hσ i)
  rw [← hv,label_fixed l v h σ hl]

end
end
end Sudoku.Compression
