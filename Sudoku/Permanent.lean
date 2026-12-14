module

public import Sudoku.Sampling
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.MvPolynomial.Basic

/-! # Skeletons as a coefficient of a permanent power

Each symbol chooses one permutation. Its monomial records one letter per box;
the exponents in the product count how often each letter occurs in each box.
-/

namespace Sudoku
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def profile (p : Sample m) : Cell m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun e ↦
    Fintype.card (Fibre (fun s ↦ p s e.1) e.2)

def targetProfile (m : ℕ) : Cell m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ ↦ m

theorem profile_eq_iff (p : Sample m) : profile p = targetProfile m ↔ Balance p := by
  constructor
  · intro h i r
    exact DFunLike.congr_fun h (i, r)
  · intro h
    exact Finsupp.ext fun e ↦ h e.1 e.2

theorem profile_count (m : ℕ) :
    (univ.filter fun p : Sample m ↦ profile p = targetProfile m).card = skeletonCount m := by
  have h : (univ.filter fun p : Sample m ↦ profile p = targetProfile m) =
      univ.filter (Balance (m := m)) := by
    ext p
    simp [profile_eq_iff]
  rw [h, ← Fintype.card_subtype]
  exact Fintype.card_congr (sampleEquiv m)

variable {R : Type*} [CommSemiring R]

/-- Entries are indexed by (box, letter); Mathlib's permanent permutes row indices. -/
def permMatrix (z : Cell m → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r i ↦ z (i, r)

theorem permanent_power (z : Cell m → R) :
    (permMatrix z).permanent ^ (m ^ 2) =
      ∑ p : Sample m, ∏ e, z e ^ profile p e := by
  have h (p : Sample m) : (∏ e, z e ^ profile p e) =
      ∏ s, ∏ i, z (i, p s i) := by
    rw [Fintype.prod_prod_type, prod_comm (s := (univ : Finset (Symbol m)))]
    apply prod_congr rfl
    intro i _
    rw [← Fintype.prod_fiberwise (fun s ↦ p s i) (fun s ↦ z (i, p s i))]
    apply prod_congr rfl
    intro r _
    calc
      _ = ∏ _s : Fibre (fun s ↦ p s i) r, z (i, r) := by
        rw [prod_const, card_univ]
        rfl
      _ = _ := prod_congr rfl fun s _ ↦ congrArg (fun a ↦ z (i, a)) s.property.symm
  simp_rw [h]
  have hd := Fintype.prod_sum (fun (_ : Symbol m) (σ : Equiv.Perm (Fin m)) ↦
    ∏ i, z (i, σ i))
  rw [prod_const, card_univ, Fintype.card_fin] at hd
  exact hd

def permanentPolynomial (m : ℕ) : MvPolynomial (Cell m) ℕ :=
  (permMatrix MvPolynomial.X).permanent ^ (m ^ 2)

theorem skeleton_coefficient (m : ℕ) :
    (permanentPolynomial m).coeff (targetProfile m) = skeletonCount m := by
  have hm (p : Sample m) :
      (∏ e, (MvPolynomial.X e : MvPolynomial (Cell m) ℕ) ^ profile p e) =
        MvPolynomial.monomial (profile p) 1 := by
    rw [← MvPolynomial.prod_X_pow_eq_monomial]
    symm
    exact prod_subset (subset_univ _) fun e _ he ↦ by
      rw [Finsupp.notMem_support_iff.mp he, pow_zero]
  unfold permanentPolynomial
  rw [permanent_power, MvPolynomial.coeff_sum]
  simp_rw [hm, MvPolynomial.coeff_monomial]
  rw [sum_boole, Nat.cast_id, profile_count]

end
end
end Sudoku
