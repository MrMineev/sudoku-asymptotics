module

public import Sudoku.TiltSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact cosine-power averages on a finite Fourier mesh -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
variable {n q : ℕ} {ζ : ℂ}

def half (w : ℂ) := (1 + w.re) / 2
def middle (n : ℕ) := ((2*n).choose n : ℝ) / 4 ^ n

private theorem half_identity {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) :
    ((half w ^ n : ℝ) : ℂ) * 4 ^ n = (w + 1) ^ (2*n) / w ^ n := by
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have he : (half w : ℂ) * 4 * w = (w + 1) ^ 2 := by
    have hc : w * conj w = 1 := by rw [Complex.mul_conj', hw]; norm_num
    have hr : w + conj w = 2 * (w.re : ℂ) := by apply Complex.ext <;> simp; ring
    unfold half
    push_cast
    linear_combination w * -hr + hc
  rw [Complex.ofReal_pow, ← mul_pow, pow_mul, eq_div_iff (pow_ne_zero _ hn), ← mul_pow, he]

theorem half_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hq : 2*n < q) :
    (∑ j : Fin q, half (ζ ^ j.val) ^ n) = (q : ℝ) * middle n := by
  have hn : n < q := by omega
  have he (j : Fin q) :
      ((half (ζ ^ j.val) ^ n : ℝ) : ℂ) * 4 ^ n =
      ∑ r ∈ range (2*n+1), ((ζ ^ j.val) ^ r / (ζ ^ j.val) ^ n) * (2*n).choose r := by
    rw [half_identity (by rw [norm_pow, hz.norm'_eq_one (NeZero.ne q), one_pow]), add_pow,
      div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro r _
    rw [one_pow, mul_one, div_eq_mul_inv]; ring
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (pow_ne_zero n (by norm_num : (4 : ℂ) ≠ 0))
  rw [Complex.ofReal_sum, sum_mul]
  simp_rw [he]
  rw [sum_comm]
  have ht (r) (hr : r ∈ range (2*n+1)) :
      (∑ j : Fin q, ((ζ ^ j.val) ^ r / (ζ ^ j.val) ^ n) * (2*n).choose r) =
        if r = n then (q : ℂ) * (2*n).choose n else 0 := by
    rw [← sum_mul, root_filter hz (by have := mem_range.mp hr; omega) hn]
    split <;> simp_all only [zero_mul]
  rw [sum_congr rfl ht, sum_ite_eq' _ n, ite_eq_left (mem_range.mpr (by omega))]
  unfold middle
  push_cast
  field_simp

end
end
end Sudoku.Mesh
