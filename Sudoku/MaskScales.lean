module

public import Sudoku.MaskFrequency

/-! # Scalar series estimates retaining the missing linear terms -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Letters Real
open scoped Classical
noncomputable section
variable {m n : ℕ} {a b δ : ℝ}

theorem series_quadratic {f : ℕ → ℝ} {u : ℝ} (ha : 0 ≤ a)
    (h₀ : f 0 = 1) (h₁ : f 1 = 0)
    (h : ∀ j : ℕ, 2 ≤ j → term f u j ≤ (1/2 : ℝ)^j * (a * exp a)) (n : ℕ) :
    series n f u ≤ exp (2*a) := by
  have ht : ∑ j ∈ range n, term f u (j+1) ≤ a * exp a := by
    apply le_trans (b := ∑ j ∈ range n, (1/2 : ℝ)^(j+1) * (a * exp a))
    · apply sum_le_sum
      intro j _
      cases j with
      | zero => simp [term,h₁]; positivity
      | succ j => exact h _ (by omega)
    rw [← sum_mul]
    apply mul_le_of_le_one_left (by positivity)
    simp_rw [pow_succ]
    rw [← sum_mul]
    have he := geom_sum_mul (1/2 : ℝ) n
    linarith [show 0 ≤ (1/2 : ℝ)^n by positivity]
  rw [series,sum_range_succ',show term f u 0 = 1 by simp [term,h₀],two_mul,exp_add]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp a) (exp_pos a).le
  linarith [one_le_exp ha]

theorem scaled_term {x u y : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hy : 0 ≤ y) (he : x*u*exp 1 ≤ n*y) :
    x^n * u^n / n.factorial ≤ y^n := by
  have hf := falling_lower (le_refl n)
  rw [Nat.descFactorial_self] at hf
  apply le_of_mul_le_mul_right _ (show 0 < exp 1 ^ n by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← mul_pow,← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) he n).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right hf (pow_nonneg hy n)).trans
  exact le_of_eq (by ring)

def columnScale (δ D : ℝ) :=
  8 * exp 1 * (1 + 2 * centreScale δ + 8 * (2 / δ + centreScale δ ^ 2)^2 * D)

theorem columnScale_pos (hδ : 0 < δ) (z : Cell m → ℂ) : 0 < columnScale δ (deviation z) := by
  unfold columnScale centreScale deviation
  positivity

theorem column_series (hδ : 0 < δ) (z : Cell m → ℂ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    series m (columns δ z) (√a / columnScale δ (deviation z)) ≤ exp (2*a) := by
  apply series_quadratic ha (by simp [columns]) (by simp [columns])
  intro j hj
  have hn : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hp := columnScale_pos hδ z
  have he : 4 * budget δ z j * (√a / columnScale δ (deviation z)) * exp 1 ≤
      j * (1/2 * √a) := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hp]
    unfold columnScale budget letterBudget
    have hx : 0 ≤ 32 * √a * exp 1 * (2 / δ + centreScale δ ^ 2)^2 * deviation z := by
      unfold deviation; positivity
    nlinarith [mul_le_mul_of_nonneg_right hn hx]
  rw [term,columns,ite_eq_right (show j ≠ 1 by omega)]
  apply (scaled_term (by unfold budget letterBudget centreScale deviation; positivity)
    (by positivity) (by positivity) he).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := pow_le_pow_of_le_one (sqrt_nonneg a) (sqrt_le_one.mpr ha') hj
  rw [sq_sqrt ha] at h
  exact h.trans (le_mul_of_one_le_right ha (one_le_exp ha))

def rowScale := 2 * exp 1 * √(3 * exp 1 ^ 2)

theorem rowScale_pos : 0 < rowScale := by unfold rowScale; positivity

theorem row_term (hm : 0 < m) (hn : 2 ≤ n) (hb : 0 ≤ b) :
    term (rows m) (√m * (√a*b) / rowScale) n ≤
      (1/2 : ℝ)^n * (√(√n) * (√a*b) / n)^n := by
  have hn' : 0 < n := by omega
  have he := rowScale_pos
  rw [term,rows,ite_eq_right (show n ≠ 1 by omega),rowWeight,← mul_pow (1/2 : ℝ)]
  apply scaled_term (by positivity) (by positivity) (by positivity)
  rw [sqrt_div (by positivity),sqrt_mul (by positivity)]
  unfold rowScale
  exact le_of_eq (by field_simp)

theorem fourth (ha : 0 ≤ a) : (√(√a))^4 = a := by
  rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt ha]

theorem row_factor (hn : 2 ≤ n) (ha : 0 ≤ a) (hb : b = 1 ∨ b = √(√a)) :
    (√(√n) * (√a*b) / n)^n ≤ a * exp a := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn'' : 0 < (n : ℝ) := by linarith
  have hb' : 0 ≤ b := by rcases hb with rfl | rfl <;> positivity
  by_cases h : a ≤ 1
  · have hs : b ≤ 1 := by
      rcases hb with rfl | rfl
      · exact le_rfl
      exact sqrt_le_one.mpr (sqrt_le_one.mpr h)
    have hr : √(√n) ≤ (n : ℝ) := by
      have hx : √n ≤ (n : ℝ) := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
      exact (sqrt_le_sqrt hx).trans hx
    have he : √(√n) * (√a*b) / n ≤ √a := by
      rw [div_le_iff₀ hn'',mul_comm (√a) (n : ℝ)]
      exact mul_le_mul hr (mul_le_of_le_one_right (sqrt_nonneg _) hs) (by positivity) hn''.le
    apply (pow_le_pow_left₀ (by positivity) he n).trans
    have ht := pow_le_pow_of_le_one (sqrt_nonneg a) (sqrt_le_one.mpr h) hn
    rw [sq_sqrt ha] at ht
    exact ht.trans (le_mul_of_one_le_right ha (one_le_exp ha))
  have hs : b ≤ √(√a) := by
    rcases hb with rfl | rfl
    · exact one_le_sqrt.mpr (one_le_sqrt.mpr (le_of_not_ge h))
    exact le_rfl
  have he : √(√n) * (√a*b) / n ≤ exp (a/n) := by
    apply (div_le_iff₀ hn'').mpr
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sqrt_nonneg a))
      (sqrt_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (a/n)) hn''.le)
    rw [add_mul,div_mul_cancel₀ _ hn''.ne',one_mul]
    rcases le_total (n : ℝ) a with hl | hl
    · apply le_trans _ (le_add_of_nonneg_right hn''.le)
      apply (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (sqrt_le_sqrt hl)) (by positivity :
        0 ≤ √a * √(√a))).trans
      rw [mul_left_comm, mul_self_sqrt (sqrt_nonneg _),mul_self_sqrt ha]
    apply le_trans _ (le_add_of_nonneg_left ha)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (sqrt_le_sqrt hl)
      (sqrt_le_sqrt (sqrt_le_sqrt hl)) (by positivity) (by positivity)) (sqrt_nonneg _)).trans
    rw [mul_left_comm,mul_self_sqrt (sqrt_nonneg _),mul_self_sqrt hn''.le]
  apply (pow_le_pow_left₀ (by positivity) he n).trans
  rw [← exp_nat_mul,mul_div_cancel₀ _ hn''.ne']
  exact le_mul_of_one_le_left (exp_pos _).le (le_of_not_ge h)

theorem row_series (hm : 0 < m) (ha : 0 ≤ a) (hb : b = 1 ∨ b = √(√a)) :
    series (m^2) (rows m) (√m * (√a*b) / rowScale) ≤ exp (2*a) := by
  apply series_quadratic ha (by simp [rows,rowWeight]) (by simp [rows])
  intro j hj
  have hb' : 0 ≤ b := by rcases hb with rfl | rfl <;> positivity
  exact (row_term hm hj hb').trans
    (mul_le_mul_of_nonneg_left (row_factor hj ha hb) (by positivity))

end
end
end Sudoku.Network.Masking
