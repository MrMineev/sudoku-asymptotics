module

public import Sudoku.CellCost
public import Sudoku.TableAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The gauge-close Fourier tail at the scale of the skeleton main term -/

namespace Sudoku.Mesh
@[expose] public section
open Real Finset
noncomputable section
variable {m q K : ℕ} {ζ : ℂ} {ρ δ : ℝ}

private theorem mass_power (hm : 3 ≤ m) : mass (m ^ 2) ^ (2*m) ≤ mass (m ^ 3) := by
  have hm' : 0 < m := by omega
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h : mass (m ^ 2) * m ≤ 1 := by
    have h₁ := mass_scale (pow_pos hm' 2)
    have hs : 1 ≤ Stirling.stirlingSeq (m ^ 2) := by
      apply le_trans _ (Stirling.sqrt_pi_le_stirlingSeq (by positivity))
      rw [le_sqrt (by norm_num) pi_pos.le]; linarith [two_le_pi]
    rw [Nat.cast_pow, sqrt_mul (by norm_num), sqrt_sq (by positivity)] at h₁
    have ht : 1 ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [← h₁, mul_assoc, mul_comm (√2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le ht hs))
      (mass_pos (pow_pos hm' 2)).le
  have hp : mass (m ^ 2) ≤ 1 / m := (le_div_iff₀ (by positivity)).mpr h
  have hl := mass_lower (pow_pos hm' 3)
  rw [Nat.cast_pow] at hl
  calc
    _ ≤ (1 / (m : ℝ)) ^ (2*m) := pow_le_pow_left₀ (mass_pos (pow_pos hm' 2)).le hp _
    _ ≤ (1 / (m : ℝ)) ^ 4 := pow_le_pow_of_le_one (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; linarith) (by omega)
    _ ≤ 1 / (3 * (m : ℝ)^3) := by field_simp; linarith
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith

theorem mass_skeleton (hm : 3 ≤ m) :
    ((m.factorial : ℝ) * mass m) ^ (m ^ 2) ≤ skeletonMain m := by
  have hm' : 0 < m := by omega
  have h := mass_power hm
  have hp (k : ℕ) : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold mass at h ⊢
  rw [mul_div_cancel₀ _ (hp _).ne', ← pow_mul, show m * m^2 = m^3 by ring, skeletonMain]
  rw [div_pow, ← pow_mul, show m ^ 2 * (2*m) = m^3 * 2 by ring,
    pow_mul' _ _ 2, Nat.cast_pow, Nat.cast_pow,
    show (((m : ℝ)^2 / exp 1)^2) = (m / exp 1) * (m^3 / exp 1) by ring, mul_pow,
    div_le_div_iff₀ (by positivity) (hp _)] at h
  rw [le_div_iff₀ (hp _)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((m : ℝ)^3 / exp 1) ^ (m ^ 3))
  convert h using 1 <;> ring

theorem close_tail [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hq : 16 * m ^ 2 ≤ q) (hr : 0 ≤ ρ)
    (hd : 6 * (δ + 16 / q) ≤ (1 / 10000000000 : ℝ) ^ 2)
    (ht : log m + 1 ≤ tilt m ρ)
    (R : Set (Cell m → ℂ))
    (hp : ∀ k : Cell m → Fin q, phase ζ k ∉ R →
      ∀ a b : Shifts m q, rotate ζ (phase ζ k) a b ∈ outliers ρ K) :
    ‖regionTail ζ q (R ∪ {w | ¬Close w δ})‖ ≤
      skeletonMain m * exp ((401000000000 + 2 * log q) * m - K * tilt m ρ) := by
  have hm' : 0 < m := by omega
  have hq' : 4*m < q := by have := Nat.le_self_pow (by decide : 2 ≠ 0) m; omega
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let U := R ∪ {w | ¬Close w δ}
  have he (z : Cell m → ℂ) : ‖Uᶜ.indicator integrand z‖ =
      (Rᶜ ∩ {w | Close w δ}).indicator (fun w ↦ ‖integrand w‖) z := by
    by_cases h : z ∈ R <;> by_cases hc : Close z δ <;> simp [U, h, hc]
  have hs := norm_sum_le (univ : Finset (Cell m → Fin q)) (fun k ↦ Uᶜ.indicator integrand (phase ζ k))
  simp_rw [he] at hs
  have hc := pow_le_pow_left₀ (cost_nonneg ζ q m ρ) (cost_bound hz hm hq' ht) (m^2)
  have hf := hs.trans ((close_sum hz hm hq hr hd R hp).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (exp_pos _).le)
    (sq_nonneg _)))
  rw [regionTail, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (m.factorial : ℝ) ^ (m^2))).trans
  have heq : ((q : ℝ) ^ m) ^ 2 = exp (2 * log q * m) := by
    rw [show 2 * log q * m = 2 * ((m : ℝ) * log q) by ring,
      show (2 : ℝ) = ↑(2 : ℕ) by norm_num, exp_nat_mul, exp_nat_mul, exp_log hqp]
  rw [heq, mul_pow, mul_pow (mass m), ← exp_nat_mul, Nat.cast_pow,
    show (4 : ℝ)^m = exp (m * log 4) by rw [exp_nat_mul, exp_log (by norm_num)]]
  have h₁ := mass_skeleton (show 3 ≤ m by omega)
  have h₂ : exp (2 * log q * m) * exp (400000000000 * m - K * tilt m ρ) *
      exp (m * log 4) * exp ((m : ℝ)^2 * (700000001 / m)) ≤
      exp ((401000000000 + 2 * log q) * m - K * tilt m ρ) := by
    rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp,
      show (m : ℝ)^2 * (700000001 / m) = 700000001 * m by field_simp]
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
      (Nat.cast_nonneg (α := ℝ) m)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity)
    (by unfold skeletonMain; positivity)) (by positivity))
  rw [mul_pow (m.factorial : ℝ)]
  exact le_of_eq (by ring)

end
end
end Sudoku.Mesh
