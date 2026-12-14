module

public import Sudoku.AnalyticWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The terms of weight at most three in exp(a+b+c), with weights 1,2,3 -/

namespace Sudoku.AnalyticWeights
@[expose] public section
open Finset
noncomputable section
variable {a b c : ℂ} {t : ℝ}

def cubic (a b c : ℂ) := 1 + a + b + c + a^2/2 + a*b + a^3/6

structure Graded (t : ℝ) (a b c : ℂ) : Prop where
  first : ‖a‖ ≤ t
  second : ‖b‖ ≤ t^2
  third : ‖c‖ ≤ t^3

theorem Graded.total (h : Graded t a b c) (ht : t ≤ 1) : ‖a+b+c‖ ≤ 3*t := by
  have hp := (norm_nonneg _).trans h.first
  linarith only [norm_add_le (a+b) c,norm_add_le a b,h.first,h.second,h.third,
    pow_le_of_le_one hp ht (by decide : 2 ≠ 0),pow_le_of_le_one hp ht (by decide : 3 ≠ 0)]

private theorem cubic_single {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1 + x + x^2/2 + x^3/6)‖ ≤ ‖x‖^4 := by
  have he := Complex.exp_bound hx (show 0 < 4 by decide)
  norm_num [sum_range_succ,Nat.factorial] at he
  linarith [pow_nonneg (norm_nonneg x) 4]

theorem Graded.error (h : Graded t a b c) (ht : t ≤ 1/3) :
    ‖Complex.exp (a+b+c) - cubic a b c‖ ≤ 100*t^4 := by
  let x := a+b+c
  have hp := (norm_nonneg _).trans h.first
  have hx : ‖x‖ ≤ 3*t := h.total (by linarith)
  have hy : ‖b+c‖ ≤ 2*t^2 := by
    linarith [norm_add_le b c,h.second,h.third,
      pow_le_pow_of_le_one hp (by linarith) (by decide : 2 ≤ 3)]
  have h₂ : ‖a*c + (b+c)^2/2‖ ≤ 3*t^4 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
    exact (add_le_add (mul_le_mul h.first h.third (norm_nonneg _) hp)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy 2)
        (by norm_num))).trans_eq (by ring)
  have h₃ : ‖(b+c)*(x^2+x*a+a^2)/6‖ ≤ 5*t^4 := by
    have hb : ‖x^2+x*a+a^2‖ ≤ 13*t^2 := by
      apply (norm_add_le _ _).trans
      apply (add_le_add (norm_add_le _ _) le_rfl).trans
      rw [norm_pow,norm_mul,norm_pow]
      exact (add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
        (mul_le_mul hx h.first (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) h.first 2)).trans_eq (by ring)
    rw [norm_div,norm_mul,Complex.norm_ofNat]
    apply (div_le_div_of_nonneg_right (mul_le_mul hy hb (norm_nonneg _) (by positivity))
      (by norm_num)).trans
    linarith [pow_nonneg hp 4]
  have he : Complex.exp (a+b+c) - cubic a b c =
      Complex.exp x - (1 + x + x^2/2 + x^3/6) +
        (a*c + (b+c)^2/2) + (b+c)*(x^2+x*a+a^2)/6 := by
    unfold x cubic
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((cubic_single (show ‖x‖ ≤ 1 by linarith)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hx 4)) h₂)) h₃).trans
  linarith [pow_nonneg hp 4]

end
end
end Sudoku.AnalyticWeights
