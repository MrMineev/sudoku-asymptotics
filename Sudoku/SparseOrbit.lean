module

public import Sudoku.BlockPolarization
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Unitary orbits of words with few exceptional letters -/

namespace Sudoku.Compression
@[expose] public section
open Finset Matrix Equiv
open scoped Classical
noncomputable section
variable {m r s : ℕ}

abbrev LetterMap (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev WordMap (m : ℕ) := Matrix (Word m) (Word m) ℂ

def tensor (A : LetterMap m) : WordMap m :=
  .of fun x y ↦ ∏ i, A (x i) (y i)

theorem tensor_mul (A B : LetterMap m) : tensor (A * B) = tensor A * tensor B := by
  ext x y
  simp only [tensor,of_apply,Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib]

theorem tensor_one (m : ℕ) : tensor (1 : LetterMap m) = 1 := by
  ext x y
  simp only [tensor,of_apply,Matrix.one_apply,Fintype.prod_ite_zero,prod_const_one,
    ← funext_iff]

theorem tensor_star (A : LetterMap m) : tensor (star A) = star (tensor A) := by
  ext x y
  simp [tensor]

theorem tensor_unitary {U : LetterMap m} (hu : U ∈ unitaryGroup _ ℂ) :
    tensor U ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff,← tensor_star,← tensor_mul,mem_unitaryGroup_iff.mp hu,tensor_one]

def Sparse (r s : ℕ) (y : Word m) : Prop := #{i | r ≤ (y i).val} ≤ s

def orbit (m r s : ℕ) : Submodule ℂ (Word m → ℂ) :=
  Submodule.span ℂ {v | ∃ U ∈ unitaryGroup (Fin m) ℂ, ∃ y : Word m,
    Sparse r s y ∧ v = fun x ↦ tensor U x y}

abbrev Label (m r : ℕ) := Fin r ⊕ Symbol m

def slots (l : Symbol m → Label m r) := univ.filter fun i ↦ (l i).isRight

def slot (hr : r ≤ m) (A : LetterMap m) (w : Symbol m → Fin m → ℂ)
    (j : Label m r) (a : Fin m) : ℂ :=
  Sum.elim (fun b ↦ A a (b.castLE hr)) (fun i ↦ w i a) j

variable {l : Symbol m → Label m r} {f : Word m → ℂ}

theorem rotate_slots (hr : r ≤ m) (hl : (slots l).card ≤ s)
    (hf : ∀ U ∈ unitaryGroup (Fin m) ℂ, ∀ y : Word m, Sparse r s y →
      ∑ x, f x * tensor U x y = 0)
    (U : LetterMap m) (hu : U ∈ unitaryGroup _ ℂ) (w : Symbol m → Fin m → ℂ) :
    ∑ x, f x * ∏ i, slot hr U w (l i) (x i) = 0 := by
  let g := fun (j : Label m r) (b : Fin m) ↦
    Sum.elim (fun a : Fin r ↦ if b = a.castLE hr then (1:ℂ) else 0)
      (fun i ↦ (star U *ᵥ w i) b) j
  have he (j : Label m r) (a : Fin m) :
      slot hr U w j a = ∑ b, U a b * g j b := by
    cases j with
    | inl i => simp [slot,g]
    | inr i =>
      change w i a = (U *ᵥ (star U *ᵥ w i)) a
      rw [mulVec_mulVec,mem_unitaryGroup_iff.mp hu,one_mulVec]
  simp_rw [he,Fintype.prod_sum,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  simp_rw [← mul_assoc]
  rw [← sum_mul]
  by_cases hy : Sparse r s y
  · exact mul_eq_zero_of_left (hf U hu y hy) _
  apply mul_eq_zero_of_right
  by_contra hn
  apply hy
  apply le_trans _ hl
  apply card_le_card
  intro i hi
  have hi' := (mem_filter.mp hi).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  cases hj : l i with
  | inr => rfl
  | inl b =>
    have hne : y i ≠ b.castLE hr := fun e ↦ by rw [e] at hi'; exact (not_lt.mpr hi') b.isLt
    exact False.elim (hn (prod_eq_zero (mem_univ i) (by simp [hj,g,hne])))

theorem arbitrary_slots (hr : r ≤ m) (hl : (slots l).card ≤ s)
    (hf : ∀ U ∈ unitaryGroup (Fin m) ℂ, ∀ y : Word m, Sparse r s y →
      ∑ x, f x * tensor U x y = 0)
    (z : Label m r → Fin m → ℂ) : ∑ x, f x * ∏ i, z (l i) (x i) = 0 := by
  let q := fun (j : Label m r) (a : Fin m) ↦
    Sum.elim (fun b : Fin r ↦ MvPolynomial.X (a,b.castLE hr))
      (fun i ↦ MvPolynomial.C (z (.inr i) a)) j
  let p : Poly (Fin m) := ∑ x : Word m, MvPolynomial.C (f x) * ∏ i, q (l i) (x i)
  let w := fun i ↦ z (.inr i)
  have he (A : LetterMap m) : value p A =
      ∑ x, f x * ∏ i, slot hr A w (l i) (x i) := by
    simp only [value,p,map_sum,map_mul,MvPolynomial.eval_C,map_prod]
    apply sum_congr rfl
    intro x _
    congr 1
    apply prod_congr rfl
    intro i _
    cases l i <;> simp [q,slot,w]
  let A : LetterMap m := .of fun a b ↦ if hb : b.val < r then z (.inl ⟨b.val,hb⟩) a else 0
  have hz (j : Label m r) (a) : slot hr A w j a = z j a := by
    cases j with
    | inl b => simp [slot,A]
    | inr => rfl
  have hp := unitary_identity p (fun U hu ↦ (he U).trans (rotate_slots hr hl hf U hu w)) A
  simpa only [he,hz] using hp

theorem orbit_mem (hr : r ≤ m) (hl : (slots l).card ≤ s) (v : Word m → ℂ)
    (h : ∀ i j, l i = l j → ∀ x, v (x ∘ swap i j) = v x) :
    v ∈ orbit m r s := by
  by_contra hn
  obtain ⟨φ,hφ,hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let f := fun x : Word m ↦ φ (Pi.single x 1)
  have he (u : Word m → ℂ) : φ u = ∑ x, f x * u x := by
    have hd : u = ∑ x, u x • (Pi.single x (1:ℂ) : Word m → ℂ) := by
      funext y
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hd,map_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [map_smul,smul_eq_mul,mul_comm]
  apply hφ
  rw [he]
  apply polarization l f v h
  apply arbitrary_slots hr hl
  intro U hu y hy
  have hu' : (fun x ↦ tensor U x y) ∈ orbit m r s :=
    Submodule.subset_span ⟨U,hu,y,hy,rfl⟩
  have hv := Submodule.mem_map_of_mem hu' (f := φ)
  rwa [hm,Submodule.mem_bot,he] at hv

end
end
end Sudoku.Compression
