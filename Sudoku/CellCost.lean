module

public import Sudoku.Poisson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The tilted cost of a cell is at most the Poisson scale times exp(O(1/m)). -/

namespace Sudoku.Mesh
@[expose] public section
open Real
noncomputable section
variable {n m q : ℕ} {ζ : ℂ} {ρ : ℝ}

theorem mass_ratio (hn : 0 < n) (hnm : n ≤ m) {c : ℝ} (hc : 0 ≤ c)
    (h : (m : ℝ) ≤ c ^ 2 * n) : mass n ≤ mass m * c := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √n)
  rw [mul_assoc]
  apply (mass_le hn hnm).trans
  apply mul_le_mul_of_nonneg_left _ (mass_pos (hn.trans_le hnm)).le
  rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
  exact h

theorem narrow [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hq : 4*m < q) :
    scalar ζ q (m - 302120960) ≤ q * (mass m * exp (700000000 / m)) := by
  let n := m - 302120960
  have hn : 0 < n := by unfold n; omega
  have hnm : n ≤ m := Nat.sub_le _ _
  have he : (n : ℝ) = m - 302120960 := by
    unfold n; rw [Nat.cast_sub (by omega)]; norm_num
  have ht : (m : ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by unfold n; omega)
  apply (scalar_mass hz hn (by omega) he.le).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr : mass n ≤ mass m * exp (302120960 / n) := by
    apply (mass_ratio hn hnm (by positivity : 0 ≤ (302120960 : ℝ)/n + 1) _).trans
    · exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (mass_pos (hn.trans_le hnm)).le
    · have hl : 1 ≤ (302120960 : ℝ) / n + 1 := le_add_of_nonneg_left (by positivity)
      calc
        _ = (302120960 / (n : ℝ) + 1) * n := by
          rw [add_mul, div_mul_cancel₀ _ (by positivity)]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hl (by decide : 2 ≠ 0)) (by positivity)
  apply (mul_le_mul_of_nonneg_right hr (exp_pos _).le).trans
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mass_pos (hn.trans_le hnm)).le
  rw [exp_le_exp]
  have := hn.trans_le hnm
  field_simp
  linarith

theorem broad [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hq : 4*m < q) :
    scalar ζ q (m / 5) ≤ q * (mass m * exp 1) := by
  let n := m / 5
  have hn : 0 < n := by unfold n; omega
  have hnm : n ≤ m := Nat.div_le_self _ _
  have hl : (40000 : ℝ) ≤ n := by exact_mod_cast (show 40000 ≤ n by unfold n; omega)
  have he : (n : ℝ) ≤ m / 5 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show n * 5 ≤ m by unfold n; omega)
  have ht : (m : ℝ) ≤ 6*n := by exact_mod_cast (show m ≤ 6*n by unfold n; omega)
  apply (scalar_mass hz hn (by omega) he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr := mass_ratio hn hnm (by norm_num : (0 : ℝ) ≤ 5/2) (by linarith)
  apply (mul_le_mul_of_nonneg_right hr (exp_pos _).le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_pos (hn.trans_le hnm)).le
  rw [← le_div_iff₀ (exp_pos _), div_eq_mul_inv (exp 1), ← exp_neg]
  have h : (401 : ℝ) / n ≤ 1 / 50 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hp : 49 / 50 ≤ exp (-(401 / n)) := by linarith [add_one_le_exp (-(401 / n))]
  exact le_trans (by norm_num : (5 : ℝ) / 2 ≤ 27 / 10 * (49 / 50))
    (mul_le_mul (by linarith [exp_one_gt_d9]) hp (by norm_num) (exp_pos _).le)

theorem cost_nonneg (ζ : ℂ) (q m : ℕ) (ρ : ℝ) : 0 ≤ cost ζ q m ρ := by
  have h (r) : 0 ≤ scalar ζ q r := Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le
  exact add_nonneg (le_max_of_le_left (h _)) (mul_nonneg (exp_pos _).le (h _))

theorem cost_bound [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hq : 4*m < q) (ht : log m + 1 ≤ tilt m ρ) :
    cost ζ q m ρ ≤ q * (mass m * exp (700000001 / m)) := by
  have hm' : 0 < m := by omega
  have hp := mass_pos hm'
  have hb (x : ℝ) : exp x * scalar ζ q (m / 5) ≤ q * (mass m * exp (x + 1)) := by
    apply (mul_le_mul_of_nonneg_left (broad hz hm hq) (exp_pos x).le).trans_eq
    rw [exp_add]; ring
  have he : 1 ≤ exp (700000000 / m) := one_le_exp_iff.mpr (by positivity)
  have ha : exp (-1) * scalar ζ q (m / 5) ≤ q * (mass m * exp (700000000 / m)) := by
    apply (hb _).trans
    rw [neg_add_cancel, exp_zero]
    gcongr
  unfold cost
  apply (add_le_add (max_le (narrow hz hm hq) ha) (hb _)).trans
  rw [← mul_add, ← mul_add, show (700000001 : ℝ)/m = 700000000/m + 1/m by ring,
    exp_add (700000000/m)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hl : exp (-tilt m ρ + 1) ≤ 1 / m := by
    rw [one_div, ← exp_log (by positivity : 0 < (m : ℝ)), ← exp_neg, exp_le_exp]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  linarith [mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ 1 / m)]

end
end
end Sudoku.Mesh
