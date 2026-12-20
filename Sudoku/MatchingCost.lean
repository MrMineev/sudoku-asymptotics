module

public import Sudoku.ColourMatching
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp

/-! # Paying for the column reserves by an exponential moment -/

namespace Sudoku.Matching
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m k : ℕ} {δ : ℝ}

theorem choose_cost (hδ : 0 < δ) (b m : ℕ) :
    ((b+m).choose m : ℝ) ≤ exp δ ^ m * (1+1/δ)^b := by
  have h := single_le_sum
    (f := fun i ↦ δ^i * (1:ℝ)^(b+m-i) * ((b+m).choose i : ℝ))
    (fun i _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right b m)))
  rw [← add_pow,one_pow,mul_one,Nat.choose_symm_add] at h
  apply le_of_mul_le_mul_left _ (pow_pos hδ b)
  apply h.trans
  rw [pow_add,show δ^b * (exp δ ^ m * (1+1/δ)^b) =
      (δ+1)^b * exp δ ^ m by
    rw [mul_left_comm,← mul_pow,mul_add,mul_one,mul_div_cancel₀ _ hδ.ne',mul_comm]]
  gcongr
  exact add_one_le_exp _

theorem one_cost (hδ : 0 < δ) (b m : ℕ) :
    ∏ d ∈ range m, (exp (δ-1) * ((↑(d+1) : ℝ) + b)) ≤
      (m.factorial : ℝ) * exp (2*δ-1)^m * (1+1/δ)^b := by
  have he : ∏ d ∈ range m, ((↑(d+1) : ℝ) + b) = ((b+1).ascFactorial m : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  rw [prod_mul_distrib,prod_const,card_range,he,Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (choose_cost hδ b m) (by positivity)) (by positivity))
  rw [show 2*δ-1 = (δ-1)+δ by ring,exp_add,mul_pow]
  exact le_of_eq (by ring)

def peak (x z : X m) (j : Fin m) := univ.sup (fun i ↦ mult x z i j)

def moment (R : ℝ) (x z : X m) := ∏ j, R ^ peak x z j

def tilt (δ : ℝ) (k : ℕ) := (1+1/δ)^k

theorem common_bound (hδ : 0 < δ) (hk : 1 ≤ δ * k) (x z : X m) :
    (Fintype.card (Common x z) : ℝ) ≤
      ((m.factorial : ℝ) * exp (2*δ-1)^m * tilt δ k)^m * moment (tilt δ k) x z := by
  let B := fun j ↦ k * (1 + peak x z j)
  have hk' : 0 < k := Nat.pos_of_ne_zero fun he ↦ by norm_num [he] at hk
  have hb (j) : 0 < B j := Nat.mul_pos hk' (by omega)
  have hm (i j) : (mult x z i j : ℝ) ≤ δ * B j := by
    have he : mult x z i j ≤ peak x z j :=
      le_sup (f := fun i ↦ mult x z i j) (mem_univ _)
    unfold B
    rw [Nat.cast_mul,← mul_assoc]
    exact le_trans (Nat.cast_le.mpr (he.trans (Nat.le_add_left _ _)))
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hk)
  have h := count hδ.le hb hm univ univ (fun _ _ _ _ _ hn ↦ False.elim (hn (mem_univ _)))
  rw [card_univ,card_univ,Fintype.card_fin] at h
  apply h.trans
  unfold price moment
  have he (a : ℝ) : a^m = ∏ _ : Fin m, a := by simp
  rw [prod_comm,he (_ * tilt δ k),← prod_mul_distrib]
  apply prod_le_prod₀ (fun j _ ↦ prod_nonneg fun d _ ↦ by positivity)
  intro j _
  simpa only [card_univ,Fintype.card_fin,B,pow_mul,pow_add,pow_one,tilt,mul_assoc] using
    one_cost hδ (B j) m

end
end
end Sudoku.Matching
