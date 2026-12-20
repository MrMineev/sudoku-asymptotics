module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-! # Checking low coefficients by a single integer evaluation

Only coefficients below `d` need a bound. If each has absolute value below
`B` and evaluation at `B` vanishes modulo `B^d`, successive division by `X`
proves divisibility by `X^d` in the polynomial ring. Negative coefficients
are allowed. No bound on the degree of the polynomial is needed.
-/

namespace Sudoku.Mesh
@[expose] public section
open Polynomial Finset

theorem low_coeff_dvd {p : ℤ[X]} {d : ℕ} {B : ℤ} (hb : B ≠ 0)
    (hc : ∀ i < d, (p.coeff i).natAbs < B.natAbs) (he : B^d ∣ p.eval B) :
    X^d ∣ p := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    have h := congrArg (eval B) p.divX_mul_X_add
    rw [eval_add,eval_mul,eval_X,eval_C] at h
    have h₀ : B ∣ p.coeff 0 := by
      rw [show p.coeff 0 = p.eval B - p.divX.eval B * B by rw [← h]; ring]
      exact dvd_sub ((dvd_pow_self B (Nat.succ_ne_zero d)).trans he) (dvd_mul_left _ _)
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₀ (hc 0 (Nat.succ_pos d))
    rw [hz,add_zero] at h
    rw [pow_succ,← h] at he
    obtain ⟨a,ha⟩ := he
    have hd : B^d ∣ p.divX.eval B :=
      ⟨a,mul_right_cancel₀ hb (ha.trans (by ring))⟩
    have hp := p.divX_mul_X_add
    rw [hz,map_zero,add_zero] at hp
    rw [← hp,pow_succ]
    exact mul_dvd_mul (ih (fun i hi ↦ by rw [coeff_divX]; exact hc _ (by omega)) hd)
      (dvd_refl _)

/-- A subtraction-aware arithmetic expression. The two integer interpreters
avoid normalizing expanded symbolic polynomials in the kernel. -/
inductive Formula where
  | num : ℕ → Formula
  | mono : ℕ → Formula
  | plus : Formula → Formula → Formula
  | minus : Formula → Formula → Formula
  | times : Formula → Formula → Formula

namespace Formula

instance : Add Formula := ⟨plus⟩
instance : Sub Formula := ⟨minus⟩
instance : Mul Formula := ⟨times⟩
instance (n : ℕ) : OfNat Formula n := ⟨num n⟩

noncomputable def poly : Formula → ℤ[X]
  | num n => C n
  | mono n => X^n
  | plus a b => a.poly + b.poly
  | minus a b => a.poly - b.poly
  | times a b => a.poly * b.poly

def bound (d : ℕ) : Formula → ℕ
  | num n => n
  | mono _ => 1
  | plus a b | minus a b => a.bound d + b.bound d
  | times a b => d * (a.bound d * b.bound d)

def residue (B M : ℤ) : Formula → ℤ
  | num n => n % M
  | mono n => B^n % M
  | plus a b => (a.residue B M + b.residue B M) % M
  | minus a b => (a.residue B M - b.residue B M) % M
  | times a b => (a.residue B M * b.residue B M) % M

theorem residue_eq (e : Formula) (B M : ℤ) :
    e.residue B M = e.poly.eval B % M := by
  induction e with
  | num n => rw [residue,poly,eval_C]
  | mono n => rw [residue,poly,eval_pow,eval_X]
  | plus a b ha hb => rw [residue,ha,hb,poly,eval_add,← Int.add_emod]
  | minus a b ha hb => rw [residue,ha,hb,poly,eval_sub,← Int.sub_emod]
  | times a b ha hb => rw [residue,ha,hb,poly,eval_mul,← Int.mul_emod]

theorem coeff_bound (e : Formula) {d i : ℕ} (hi : i < d) :
    (e.poly.coeff i).natAbs ≤ e.bound d := by
  induction e generalizing i with
  | num n => rw [poly,coeff_C,bound]; split <;> simp
  | mono n => rw [poly,coeff_X_pow,bound]; split <;> simp
  | plus a b ha hb =>
    rw [poly,coeff_add,bound]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ha hi) (hb hi))
  | minus a b ha hb =>
    rw [poly,coeff_sub,bound]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (ha hi) (hb hi))
  | times a b ha hb =>
    rw [poly,coeff_mul,bound]
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _x ∈ antidiagonal i, a.bound d * b.bound d := by
        apply sum_le_sum
        intro x hx
        have := mem_antidiagonal.mp hx
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ha (by omega)) (hb (by omega))
      _ ≤ _ := by
        rw [sum_const,Finset.Nat.card_antidiagonal,smul_eq_mul]
        exact Nat.mul_le_mul_right _ hi

noncomputable def atX (x : ℂ) (e : Formula) : ℂ := aeval x e.poly

variable (x : ℂ) (a b : Formula)

@[simp] theorem atX_add : (a + b).atX x = a.atX x + b.atX x := map_add (aeval x) _ _
@[simp] theorem atX_sub : (a - b).atX x = a.atX x - b.atX x := map_sub (aeval x) _ _
@[simp] theorem atX_mul : (a * b).atX x = a.atX x * b.atX x := map_mul (aeval x) _ _
@[simp] theorem atX_num (n : ℕ) : (num n).atX x = n := by simp [atX,poly]
@[simp] theorem atX_mono (n : ℕ) : (mono n).atX x = x^n := by simp [atX,poly]
@[simp] theorem atX_zero : (0 : Formula).atX x = 0 := (atX_num x 0).trans Nat.cast_zero
@[simp] theorem atX_one : (1 : Formula).atX x = 1 := (atX_num x 1).trans Nat.cast_one

def power (a : Formula) : ℕ → Formula
  | 0 => 1
  | n+1 => power a n * a

@[simp] theorem atX_power (n : ℕ) : (a.power n).atX x = a.atX x ^ n := by
  induction n <;> simp_all [power,pow_succ]

theorem factor (e : Formula) {B : ℤ} {d : ℕ} (hb : e.bound d < B.natAbs)
    (hr : e.residue B (B^d) = 0) :
    ∃ f : ℂ → ℂ, Continuous f ∧ ∀ x, e.atX x = x^d * f x := by
  rw [residue_eq] at hr
  have hn : B ≠ 0 := by intro h; simp [h] at hb
  obtain ⟨q,hq⟩ := low_coeff_dvd hn (fun _ hi ↦ (coeff_bound e hi).trans_lt hb)
    (Int.dvd_of_emod_eq_zero hr)
  exact ⟨fun x ↦ aeval x q,q.continuous_aeval,fun x ↦ by simp [atX,hq]⟩

end Formula
end
end Sudoku.Mesh
