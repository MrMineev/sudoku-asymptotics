module

public import Sudoku.RectanglePack
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-! # A priori coefficient and support bounds before packing -/

namespace Sudoku.Rect.Circuit
@[expose] public section
open Finset MvPolynomial
open scoped Pointwise
abbrev Exponent := Fin 3 →₀ ℕ

def mass (s : Finset Exponent) (p : Polynomial3) :=
  ∑ e ∈ s, (p.coeff e).natAbs

theorem mass_mono (s : Finset Exponent) (d : Exponent) (c : ℤ) :
    mass s (MvPolynomial.monomial d c) ≤ c.natAbs := by
  simp only [mass,coeff_monomial,apply_ite Int.natAbs,Int.natAbs_zero,sum_ite_eq]
  split <;> simp

theorem mass_sum {I : Type} (s : Finset Exponent) (t : Finset I) (f : I → Polynomial3) :
    mass s (∑ i ∈ t, f i) ≤ ∑ i ∈ t, mass s (f i) := by
  simp only [mass,coeff_sum]
  rw [sum_comm (s := t)]
  exact sum_le_sum fun _ _ ↦ Int.natAbs_sum_le _ _

theorem mass_mul (s : Finset Exponent) (p q : Polynomial3) :
    mass s (p*q) ≤ mass p.support p * mass q.support q := by
  conv_lhs => rw [p.as_sum,q.as_sum,sum_mul]
  refine (mass_sum _ _ _).trans ?_
  rw [mass,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  refine (mass_sum _ _ _).trans ?_
  rw [mass,mul_sum]
  apply sum_le_sum
  intro j _
  rw [monomial_mul_monomial,← Int.natAbs_mul]
  exact mass_mono _ _ _

theorem mass_le (a : Circuit) (s : Finset Exponent) : mass s a.poly ≤ a.height := by
  induction a generalizing s with
  | num n =>
    rw [poly,← C_eq_natCast,C_apply,height]
    simpa using mass_mono s 0 n
  | var i => exact mass_mono s (Finsupp.single i 1) 1
  | plus a b ha hb =>
    refine le_trans ?_ (Nat.add_le_add (ha s) (hb s))
    simp only [mass,poly,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,← sum_add_distrib]
    exact sum_le_sum fun _ _ ↦ Int.natAbs_add_le _ _
  | minus a b ha hb =>
    refine le_trans ?_ (Nat.add_le_add (ha s) (hb s))
    simp only [mass,poly,coeff_sub,← sum_add_distrib]
    exact sum_le_sum fun _ _ ↦ Int.natAbs_sub_le _ _
  | times a b ha hb =>
    rw [poly,height]
    exact (mass_mul s _ _).trans (Nat.mul_le_mul (ha _) (hb _))

theorem coeff_le (a : Circuit) (e : Exponent) :
    (a.poly.coeff e).natAbs ≤ a.height := by simpa [mass] using mass_le a {e}

theorem degree_bound (s : Fin 3 → ℕ) (a : Circuit) (e : Exponent) (he : e ∈ a.poly.support) :
    ∑ i, e i * s i ≤ degree s a := by
  induction a generalizing e with
  | num n =>
    rw [poly,← C_eq_natCast,C_apply] at he
    rw [mem_singleton.mp (support_monomial_subset he)]
    simp
  | var i =>
    rw [poly,support_X,mem_singleton] at he
    simp [he,Finsupp.single_apply,ite_mul,degree]
  | plus a b ha hb =>
    rw [poly] at he
    rcases mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact le_max_of_le_left (ha _ h)
    · exact le_max_of_le_right (hb _ h)
  | minus a b ha hb =>
    rw [poly] at he
    rcases mem_union.mp (MvPolynomial.support_sub _ _ _ he) with h | h
    · exact le_max_of_le_left (ha _ h)
    · exact le_max_of_le_right (hb _ h)
  | times a b ha hb =>
    rw [poly] at he
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
    simp only [Finsupp.add_apply,add_mul,sum_add_distrib,degree]
    exact Nat.add_le_add (ha _ hi) (hb _ hj)

end
end Sudoku.Rect.Circuit
