module

public import Sudoku.Exceptions
public import Sudoku.Response
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation of the two leading logarithmic derivatives -/

namespace Sudoku
@[expose] public section
open Finset
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

theorem regular_pair {L : ℝ} (hc : CenteredAtOne z) (hn : ∀ e, ‖z e - 1‖ ≤ L)
    (hl : LineBound (z - 1) (1 / 4096)) :
    Regular (permMatrix z) L ∧ Regular (blockSquare z) L := by
  have he (n : ℕ) : (n : ℝ) * (1 / 4096) = n / 128 / 32 := by ring
  refine ⟨⟨⟨fun i ↦ (hl.cols i).trans_eq (he m), fun j ↦ (hl.rows j).trans_eq (he m)⟩,
    ⟨fun i j ↦ hn (j,i), fun i ↦ ?_, fun j ↦ ?_⟩⟩,
    ⟨⟨fun i ↦ (hl.block.1 i).trans_eq (he _), fun j ↦ (hl.block.2 j).trans_eq (he _)⟩,
    ⟨fun i j ↦ hn ((slotEquiv m j).1, (slotEquiv m i).1), fun i ↦ ?_, fun j ↦ ?_⟩⟩⟩
  · simp [permMatrix, hc.2]
  · simp [permMatrix, hc.1]
  · apply norm_le_zero_iff.mpr
    exact (sum_slots (fun j ↦ z (j, (slotEquiv m i).1) - 1)).trans (by rw [hc.2, mul_zero])
  · apply norm_le_zero_iff.mpr
    exact (sum_slots (fun i ↦ z ((slotEquiv m j).1, i) - 1)).trans (by rw [hc.1, mul_zero])

def ratioResponse (z v : Cell m → ℂ) : ℂ :=
  (m : ℂ) ^ 2 * response (permMatrix z) (permMatrix v) -
    response (blockSquare z) (blockSquare v)

private theorem block_sum {R : Type} [CommSemiring R] (f : ℂ → R) (v : Cell m → ℂ) :
    ∑ j, ∑ i, f (blockSquare v i j) = (m : R) ^ 4 * ∑ j, ∑ i, f (v (j,i)) := by
  have hr (j) : ∑ i, f (blockSquare v i j) =
      (m : R) ^ 2 * ∑ i, f (v ((slotEquiv m j).1, i)) :=
    sum_slots fun i ↦ f (v ((slotEquiv m j).1, i))
  simp_rw [hr]
  rw [← mul_sum, sum_slots (fun j ↦ ∑ i, f (v (j,i)))]
  ring

theorem ratioResponse_linear {L : ℝ} (hm : 0 < m) (hl : 0 ≤ L) (ha : Regular (permMatrix z) L)
    (hb : Regular (blockSquare z) L) (v : Cell m → ℂ) :
    ‖ratioResponse z v‖ ≤ 393216 * L * ∑ e, ‖v e‖ := by
  let s := ∑ j, ∑ i, v (j,i)
  let u := ∑ j, ∑ i, ‖v (j,i)‖
  have h₁ : ‖(m : ℂ) ^ 2 * response (permMatrix z) (permMatrix v) - m * s‖ ≤
      196608 * L * u := response_bound ha (permMatrix v)
  have h₂ := response_bound hb (blockSquare v)
  rw [block_sum (fun x ↦ x) v, block_sum norm v, Nat.cast_pow] at h₂
  have ht : ‖response (blockSquare z) (blockSquare v) - m * s‖ ≤ 196608 * L * u := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m : ℝ) ^ 6)
    rw [← Complex.norm_natCast, ← norm_pow, ← norm_mul, norm_pow, Complex.norm_natCast,
      show (m : ℂ) ^ 6 * (response (blockSquare z) (blockSquare v) - m * s) =
        ((m : ℂ) ^ 3) ^ 2 * response (blockSquare z) (blockSquare v) -
          (m : ℂ) ^ 3 * ((m : ℂ) ^ 4 * s) by ring]
    apply h₂.trans
    have hpow : (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 6 :=
      pow_le_pow_right₀ (by exact_mod_cast hm) (by decide)
    have hu : 0 ≤ u := by unfold u; positivity
    simpa only [u,mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 196608 * L * u)
  rw [ratioResponse, ← sub_sub_sub_cancel_right _ _ ((m : ℂ) * s), Fintype.sum_prod_type]
  exact (norm_sub_le_of_le h₁ ht).trans_eq (by unfold u; ring)

theorem ratioResponse_bound (hm : 0 < m) (ha : Regular (permMatrix z) 3)
    (hb : Regular (blockSquare z) 3) (v : Cell m → ℂ) :
    ‖ratioResponse z v‖ ≤ 1179648 * ∑ e, ‖v e‖ := by
  exact (ratioResponse_linear hm (by norm_num) ha hb v).trans_eq (by ring)

private theorem power_deriv {f : ℝ → ℂ} {t : ℝ} {v : ℂ}
    (h : HasDerivAt f (f t * v) t) (k : ℕ) :
    HasDerivAt (fun x ↦ f x ^ k) (f t ^ k * (k * v)) t := by
  apply (h.fun_pow k).congr_deriv
  cases k with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one, pow_succ]; ring

theorem ratio_deriv {f : ℝ → Cell m → ℂ} {t : ℝ} {v : Cell m → ℂ}
    (h : ∀ e, HasDerivAt (fun s ↦ f s e) (v e) t)
    (ha : (permMatrix (f t)).permanent ≠ 0) (hb : (blockSquare (f t)).permanent ≠ 0) :
    HasDerivAt (fun s ↦ comparisonRatio (f s))
      (comparisonRatio (f t) * ratioResponse (f t) v) t := by
  have hp := permanent_derivative (A := fun s ↦ permMatrix (f s)) (V := permMatrix v)
    (fun i j ↦ h (j,i)) ha
  have hq := permanent_derivative (A := fun s ↦ blockSquare (f s)) (V := blockSquare v)
    (fun i j ↦ h ((slotEquiv m j).1, (slotEquiv m i).1)) hb
  have hu := hp.div_const (m.factorial : ℂ)
  rw [mul_div_right_comm] at hu
  have he (s) : blockAverage (f s) =
      (blockSquare (f s)).permanent / (m ^ 3).factorial := by
    rw [blockSquare_permanent]; rfl
  have hn := div_ne_zero hb (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m ^ 3)) :
    ((m ^ 3).factorial : ℂ) ≠ 0)
  simp only [comparisonRatio, he]
  apply ((power_deriv hu (m ^ 2)).fun_div (hq.div_const _) hn).congr_deriv
  rw [ratioResponse, Nat.cast_pow]
  have hf : ((m ^ 3).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

end
end
end Sudoku
