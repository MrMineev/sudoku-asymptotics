module

public import Sudoku.SymbolPermanent
public import Sudoku.Damping
import Mathlib.Tactic.FieldSimp

/-! # Damping survives arbitrary replacements of marked columns

Work in Mathlib's transposed indexing. Expanding a replaced column costs
its one-norm and at most 1/8 in the exponent, independently of the minor.
-/

namespace Sudoku.Network
@[expose] public section
open Finset Real
noncomputable section
variable {n : ℕ} {t K : ℝ}

def Replaces (A B : Square ℂ n) (I : Finset (Fin n)) (K : ℝ) : Prop :=
  (∀ j ∉ I, ∀ i, B i j = A i j) ∧ (∀ j ∈ I, ∑ i, ‖B i j‖ ≤ K)

def remaining {n : ℕ} (I : Finset (Fin (n+1))) (j : Fin (n+1)) :=
  univ.filter fun l ↦ skip j l ∈ I

theorem remaining_card {I : Finset (Fin (n+1))} {j : Fin (n+1)} (hj : j ∈ I) :
    I.card = (remaining I j).card + 1 := by
  have h := sum_skip j (fun l ↦ if l ∈ I then (1 : ℕ) else 0)
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one,
    ite_eq_left hj] at h
  simpa [remaining,add_comm] using h

theorem Replaces.minor {A B : Square ℂ (n+1)} {I : Finset (Fin (n+1))}
    (h : Replaces A B I K) (i j : Fin (n+1)) :
    Replaces (Sudoku.minor A i j) (Sudoku.minor B i j) (remaining I j) K := by
  constructor
  · intro l hl r
    exact h.1 (skip j l) (fun he ↦ hl (mem_filter.mpr ⟨mem_univ _,he⟩)) (skip i r)
  · intro l hl
    have hu := h.2 (skip j l) (mem_filter.mp hl).2
    rw [sum_skip i] at hu
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hu

theorem minor_penalty {A : Square ℂ (n+1)} (ha : UnitPhase A)
    (ht : 0 ≤ t) (hs : t * ((n+1 : ℕ) : ℝ)^3 ≤ 1/128) (i j : Fin (n+1)) :
    exp (t * rectEnergy A) ≤ exp (t * rectEnergy (minor A i j)) * exp (1/8) := by
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (loss_bound ha i j) ht]

theorem replaced_damping {A B : Square ℂ n} {I : Finset (Fin n)}
    (ha : UnitPhase A) (hb : Replaces A B I K) (hk : 0 ≤ K)
    (ht : 0 ≤ t) (hs : t * (n : ℝ)^3 ≤ 1/128) :
    ‖B.permanent‖ * exp (t * rectEnergy A) ≤
      (n-I.card).factorial * (K * exp (1/8)) ^ I.card := by
  induction n with
  | zero =>
    have he : I = ∅ := Subsingleton.elim _ _
    simp [he,Matrix.permanent_isEmpty,rectEnergy]
  | succ n ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · have he : B = A := Matrix.ext fun i j ↦ hb.1 j (by simp) i
      simpa [he] using permanent_damping ha ht hs
    let k := (remaining I j).card
    let L : ℝ := (n-k).factorial * (K * exp (1/8)) ^ k
    have hl : 0 ≤ L := by unfold L; positivity
    have h (i) : ‖(minor B i j).permanent‖ * exp (t * rectEnergy A) ≤ L * exp (1/8) := by
      have ht' : t * (n : ℝ)^3 ≤ 1/128 :=
        le_trans (mul_le_mul_of_nonneg_left (by gcongr; omega) ht) hs
      have hu := ih (ha.minor i j) (hb.minor i j) ht'
      refine (mul_le_mul_of_nonneg_left (minor_penalty ha ht hs i j) (norm_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hu (exp_pos _).le
    rw [expand_column B j,remaining_card hj,Nat.succ_sub_succ_eq_sub,pow_succ]
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (exp_pos _).le).trans
    simp only [sum_mul,norm_mul,mul_assoc]
    apply (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)).trans
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (hb.2 j hj) (mul_nonneg hl (exp_pos _).le)).trans
    exact le_of_eq (by unfold L k; ring)

theorem factorial_ratio {a : ℕ} (ha : a ≤ n) :
    ((n-a).factorial : ℝ) * (n : ℝ)^a ≤ n.factorial * exp 1 ^ a := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : a ≤ n := by omega
      have hg : ((n : ℝ)+1)^a ≤ (n : ℝ)^a * exp 1 := by
        by_cases h : n = 0
        · have : a = 0 := by omega
          simp [this,Real.one_le_exp_iff]
        have hp : (0 : ℝ) < n := by positivity
        have hh : (n : ℝ) + 1 ≤ n * exp (1 / n) := by
          apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp.le)
          field_simp
          linarith
        refine (pow_le_pow_left₀ (by positivity) hh a).trans ?_
        rw [mul_pow,← exp_nat_mul]
        gcongr
        rw [mul_one_div,div_le_iff₀ hp,one_mul]
        exact_mod_cast hn
      rw [Nat.succ_sub_succ_eq_sub,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
        pow_succ,pow_succ (exp 1)]
      calc
        _ ≤ ((n-a).factorial : ℝ) * ((n : ℝ)^a * exp 1 * (n+1)) := by gcongr
        _ = ((n-a).factorial * (n : ℝ)^a) * exp 1 * (n+1) := by ring
        _ ≤ (n.factorial * exp 1 ^ a) * exp 1 * (n+1) := by
          gcongr ?_ * _ * _
          exact ih hn
        _ = _ := by ring

theorem replaced_bound {A B : Square ℂ n} {I : Finset (Fin n)}
    (hn : 0 < n) (ha : UnitPhase A) (hb : Replaces A B I K) (hk : 0 ≤ K)
    (ht : 0 ≤ t) (hs : t * (n : ℝ)^3 ≤ 1/128) :
    ‖B.permanent‖ ≤ n.factorial * exp (-(t * rectEnergy A)) *
      (K * exp (9/8) / n) ^ I.card := by
  have hi : I.card ≤ n := by simpa using I.card_le_univ
  have hp : (0 : ℝ) < n := by positivity
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),exp_neg,← div_eq_mul_inv,
    div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),mul_right_comm]
  apply (mul_le_mul_of_nonneg_right (replaced_damping ha hb hk ht hs) (by positivity :
    0 ≤ (n : ℝ)^I.card)).trans
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right (factorial_ratio hi) (by positivity :
    0 ≤ (K * exp (1/8))^I.card)).trans
  rw [mul_assoc,← mul_pow,mul_left_comm (exp 1),← exp_add,show (1:ℝ)+1/8 = 9/8 by norm_num]

theorem marked_replaces {z : Cell n → ℂ} {c : Centres n}
    (hz : ∀ e, ‖z e‖ = 1) (hc : ∀ i j, n * ‖c i j‖ ≤ K)
    (I : Finset (Fin n)) (v : Fin n → Fin n) :
    Replaces (permMatrix z) (markedMatrix z c I v) I (1+K) := by
  constructor
  · intro j hj i
    simp [markedMatrix,permMatrix,hj]
  · intro j hj
    simp only [markedMatrix,Matrix.of_apply,ite_eq_left hj,norm_mul,hz,one_mul]
    apply (sum_le_sum fun i _ ↦ norm_sub_le _ _).trans
    simp [sum_add_distrib,apply_ite norm,hc j (v j)]

theorem marked_bound_phase {z : Cell n → ℂ} {c : Centres n}
    (hn : 0 < n) (hz : ∀ e, ‖z e‖ = 1) (hk : 0 ≤ K) (hc : ∀ i j, n * ‖c i j‖ ≤ K)
    (ht : 0 ≤ t) (hs : t * (n : ℝ)^3 ≤ 1/128)
    (I : Finset (Fin n)) (v : Fin n → Fin n) :
    ‖(markedMatrix z c I v).permanent‖ ≤
      n.factorial * exp (-(t * rectEnergy (permMatrix z))) *
        ((1+K) * exp (9/8) / n) ^ I.card :=
  replaced_bound hn (fun i j ↦ hz (j,i)) (marked_replaces hz hc I v) (by positivity) ht hs

end
end
end Sudoku.Network
