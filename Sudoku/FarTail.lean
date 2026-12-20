module

public import Sudoku.PhaseDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The far Fourier tail at the scale of the skeleton main term

The estimate is uniform in the mesh and does not require that the region
be invariant. It does not address the intermediate part of the tail.
-/

namespace Sudoku
@[expose] public section
open Finset Real
noncomputable section
variable {m q : ℕ} {ζ : ℂ} {D ρ : ℝ} {K : ℕ}

private theorem log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * log n - n + 1 ≤ log n.factorial ∧
    log n.factorial ≤ (n : ℝ) * log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        (log x - log y) * y ≤ x - y := by
      rw [← log_div hx.ne' hy.ne']
      apply (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hx hy)) hy.le).trans
      rw [sub_mul, div_mul_cancel₀ _ hy.ne', one_mul]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      log_mul (by positivity) hf.ne']
    constructor
    · linarith [h (n + 1) n (by positivity) hp, ih.1]
    · linarith [h n (n + 1) hp (by positivity), ih.2]

theorem skeleton_cost (hm : 0 < m) :
    (m.factorial : ℝ) ^ (m ^ 2) ≤
      skeletonMain m * exp ((m : ℝ) ^ 2 * (4 * log m + 2)) := by
  have h₁ := (log_factorial_bounds hm).2
  have h₂ := (log_factorial_bounds (show 1 ≤ m ^ 2 from pow_pos hm _)).1
  have h₃ := (log_factorial_bounds (show 1 ≤ m ^ 3 from pow_pos hm _)).2
  have hp (n : ℕ) : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm'
  have hl := mul_le_mul_of_nonneg_right hs (log_nonneg hm')
  rw [skeletonMain, ← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_div (by positivity) (hp _).ne',
    log_pow, log_pow]
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, log_pow] at h₂ h₃ ⊢
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) m)]

theorem distance_tail (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : 0 < q)
    (R : Set (Cell m → ℂ)) (hd : ∀ k : Cell m → Fin q, phase ζ k ∉ R →
      PhaseDistanceAtLeast (phase ζ k) D) :
    ‖regionTail ζ q R‖ ≤ (m.factorial : ℝ) ^ (m ^ 2) * exp (-(m : ℝ) * D / 128) := by
  have hf (k : Cell m → Fin q) :
      ‖Rᶜ.indicator integrand (phase ζ k)‖ ≤ exp (-(m : ℝ) * D / 128) := by
    by_cases h : phase ζ k ∈ R
    · rw [Set.indicator_of_notMem (by simpa : phase ζ k ∉ Rᶜ), norm_zero]
      exact (exp_pos _).le
    rw [Set.indicator_of_mem (Set.mem_compl h)]
    exact integrand_decay hm (fun e ↦ by simp [phase, norm_pow, hz.norm'_eq_one hq.ne']) (hd k h)
  have hs := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun k _ ↦ hf k)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card (Cell m) = m ^ 2 by simp [Cell, sq], Nat.cast_pow] at hs
  rw [regionTail, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

theorem far_tail (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : 0 < q)
    (R : Set (Cell m → ℂ)) (hr : 0 ≤ ρ)
    (hd : ∀ k : Cell m → Fin q, phase ζ k ∉ R → PhaseOutliers (phase ζ k) ρ K)
    (hs : 128 * (m : ℝ) * (4 * log m + 3) ≤ K * ρ ^ 2) :
    ‖regionTail ζ q R‖ ≤ skeletonMain m * exp (-((m : ℝ) ^ 2)) := by
  apply (distance_tail hm hz hq R (fun k hk ↦ (hd k hk).distance hr)).trans
  apply (mul_le_mul_of_nonneg_right (skeleton_cost hm) (exp_pos _).le).trans
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold skeletonMain; positivity)
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]

end
end
end Sudoku
