module

public import Sudoku.FrameFourier
public import Sudoku.Rectangle

/-! # Factoring a frequency into one marked permanent per symbol -/

namespace Sudoku.Network
@[expose] public section
open Finset Equiv
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ}

def active (p : Mask m) (s : Symbol m) := univ.filter fun i ↦ s ∈ p i

def requests (y : Labels m) (s : Symbol m) (i : Fin m) := (y i).val s

def markedMatrix (z : Cell m → ℂ) (c : Centres m) (I : Finset (Fin m))
    (v : Fin m → Fin m) : Square ℂ m :=
  .of fun j i ↦ z (i,j) * if i ∈ I then
    (if j = v i then 1 else 0) - c i (v i) else 1

theorem marked_empty (z : Cell m → ℂ) (c : Centres m) (v : Fin m → Fin m) :
    markedMatrix z c ∅ v = permMatrix z := by
  ext
  simp [markedMatrix,permMatrix]

def response (p : Mask m) (x y : Labels m) : ℂ :=
  ∏ i, (component (p i) (y i) (x i) : ℂ) / (copies (p i) (y i)).card

def tests (c : Centres m) (r : Sample m) (p : Mask m) (y : Labels m) : ℂ :=
  ∏ i, test (c i) (p i) (fun s ↦ r s i) (y i)

theorem observation_eq (c : Centres m) (r : Sample m) (p : Mask m) (x : Labels m) :
    observation c r p x = ∑ y, tests c r p y * response p x y := by
  simp only [observation,sample,tests,response,← prod_mul_distrib,Fintype.prod_sum,
    div_mul_eq_mul_div,← mul_div_assoc]

theorem profile_monomial (z : Cell m → ℂ) (r : Sample m) :
    (∏ e, z e ^ profile r e) = ∏ s, ∏ i, z (i,r s i) := by
  rw [Fintype.prod_prod_type,prod_comm (s := (univ : Finset (Symbol m)))]
  apply prod_congr rfl
  intro i _
  rw [← Fintype.prod_fiberwise (fun s ↦ r s i) (fun s ↦ z (i,r s i))]
  apply prod_congr rfl
  intro j _
  calc
    _ = ∏ _s : Fibre (fun s ↦ r s i) j, z (i,j) := by rw [prod_const,card_univ]; rfl
    _ = _ := prod_congr rfl fun s _ ↦ congrArg (fun a ↦ z (i,a)) s.property.symm

theorem marked_monomial (z : Cell m → ℂ) (c : Centres m) (r : Sample m)
    (p : Mask m) (y : Labels m) :
    (∏ e, z e ^ profile r e) * tests c r p y =
      ∏ s, ∏ i, markedMatrix z c (active p s) (requests y s) (r s i) i := by
  simp only [profile_monomial,markedMatrix,Matrix.of_apply,active,mem_filter,mem_univ,
    true_and,requests,prod_mul_distrib]
  refine congrArg ((∏ s, ∏ i, z (i,r s i)) * ·) ?_
  rw [prod_comm]
  simp only [prod_ite_mem,univ_inter,tests,test]
  rfl

def symbolProduct (z : Cell m → ℂ) (c : Centres m) (p : Mask m) (y : Labels m) : ℂ :=
  ∏ s, (markedMatrix z c (active p s) (requests y s)).permanent

theorem sum_tests (z : Cell m → ℂ) (c : Centres m) (p : Mask m) (y : Labels m) :
    ∑ r, frequencyWeight z r * tests c r p y = symbolProduct z c p y / ∏ e, z e ^ m := by
  simp only [frequencyWeight,prod_div_distrib,div_mul_eq_mul_div,marked_monomial,← sum_div,
    symbolProduct,Matrix.permanent,Fintype.prod_sum]

theorem frequency_factor (z : Cell m → ℂ) (c : Centres m) (p : Mask m) (x : Labels m) :
    atFrequency z c p x =
      (∑ y, symbolProduct z c p y * response p x y) / ∏ e, z e ^ m := by
  simp only [atFrequency,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,observation_eq,
    Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,sum_tests,div_mul_eq_mul_div,← sum_div]

end
end
end Sudoku.Network
