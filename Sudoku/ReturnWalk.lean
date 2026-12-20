module

public import Sudoku.PeakMoment
public import Sudoku.HighTrace
import Mathlib.Tactic.FieldSimp

/-! # Four-step return probabilities via the two-step multiplicity table -/

namespace Sudoku.Matching
@[expose] public section
open Finset Real Matrix SymbolAction Network.Letters
open scoped Classical
noncomputable section
variable {m k : ℕ} {R δ : ℝ}

theorem two_step (x z : X m) :
    ((transition m)^2) z x =
      Fintype.card (Common x z) * (1 / (m.factorial : ℝ)^m)^2 := by
  rw [sq,Matrix.mul_apply,Fintype.card_subtype (fun w ↦ Orthogonal x w ∧ Orthogonal z w)]
  simp only [transition,Matrix.of_apply,sq]
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro w _
  rw [K_symm w x]
  by_cases hx : Orthogonal x w <;> by_cases hz : Orthogonal z w <;> simp [K,hx,hz]

theorem weighted_step (hδ : 0 < δ) (hR : 1 ≤ R)
    (hb : R + R / δ ≤ δ * m) {x w : X m} (h : Orthogonal x w) :
    ∑ z, K w z * moment R x z ≤ (m:ℝ)^m * (exp (2*δ)^m)^m := by
  simp only [K,ite_mul,zero_mul,← sum_filter,← mul_sum]
  rw [sum_subtype _ (p := Orthogonal w) (by simp) (moment R x)]
  apply (mul_le_mul_of_nonneg_left (moment_bound hδ hR hb h) (by positivity)).trans
  rw [mul_pow]
  exact le_of_eq (by field_simp)

theorem three_step (hδ : 0 < δ) (hk : 1 ≤ δ * k)
    (hb : tilt δ k + tilt δ k / δ ≤ δ * m) {x w : X m} (h : Orthogonal x w) :
    (transition m * (transition m)^2) w x ≤
      (tilt δ k * m)^m * exp (4*δ-1)^(m^2) / (m.factorial : ℝ)^m := by
  have hr : 1 ≤ tilt δ k := one_le_pow₀ (by simp; positivity)
  let A := ((m.factorial : ℝ) * exp (2*δ-1)^m * tilt δ k)^m
  let B := (1 / (m.factorial : ℝ)^m)^2
  have ha : 0 ≤ A := by have := zero_le_one.trans hr; unfold A; positivity
  have hb' : 0 ≤ B := sq_nonneg _
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ z, (A*B) * (K w z * moment (tilt δ k) x z) := by
      apply sum_le_sum
      intro z _
      rw [two_step]
      have hw : 0 ≤ K w z := by unfold K; split <;> positivity
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (common_bound hδ hk x z) hb') hw).trans
      change K w z * (A * _ * B) ≤ _
      exact le_of_eq (by ring)
    _ ≤ A * B * ((m:ℝ)^m * (exp (2*δ)^m)^m) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weighted_step hδ hr hb h) (mul_nonneg ha hb')
    _ = _ := by
      unfold A B
      rw [show 4*δ-1 = (2*δ-1)+2*δ by ring,exp_add,sq m,pow_mul]
      simp only [mul_pow]
      field_simp

theorem trace_bound (hδ : 0 < δ) (hk : 1 ≤ δ * k)
    (hb : tilt δ k + tilt δ k / δ ≤ δ * m) :
    fourthTrace m ≤ scale m * ((tilt δ k * m)^m * exp (4*δ-1)^(m^2)) := by
  let C := (tilt δ k * m)^m * exp (4*δ-1)^(m^2)
  let D := (m.factorial : ℝ)^m
  have hd : 0 < D := by unfold D; positivity
  have h4 : (transition m)^4 = transition m * (transition m * (transition m)^2) := by
    rw [← pow_succ',← pow_succ']
  rw [fourthTrace,h4,trace]
  calc
    _ ≤ ∑ _ : X m, C / D := by
      apply sum_le_sum
      intro x _
      rw [diag_apply,Matrix.mul_apply]
      conv_rhs => rw [← one_mul (C/D),← sum_K x,sum_mul]
      apply sum_le_sum
      intro w _
      by_cases h : Orthogonal x w
      · exact mul_le_mul_of_nonneg_left (three_step hδ hk hb h) (by
          change 0 ≤ K x w
          simp only [K,ite_eq_left h]
          positivity)
      · simp [transition,K,h]
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,scale,← card_words,Nat.cast_mul,Nat.cast_pow]
      change _ = (Fintype.card (X m) * D / D^2) * C
      field_simp

end
end
end Sudoku.Matching
