module

public import Sudoku.RectangleOuterProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform tail budget for both sizes of available-letter square -/

namespace Sudoku.Rect
@[expose] public section
open Real Mesh
noncomputable section
variable {m n k h : ℕ}

def smallRadius (m : ℕ) := radius m / 2
def threshold (m : ℕ) := cutoff m / 4

theorem threshold_bounds (hm : 10 ≤ m) (hg : 10^16 ≤ growth m) :
    2*(threshold m+1) < m ∧ 4*threshold m ≤ cutoff m ∧
    growth m ^ 19 ≤ 8*(threshold m:ℝ) := by
  have hx : 1 ≤ growth m := by linarith
  have hl : growth m ≤ growth m ^ 19 := le_self_pow₀ hx (by decide)
  have ht : growth m ^ 19 ≤ (cutoff m:ℝ) := by
    rw [cutoff,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hu : (cutoff m:ℝ) ≤ m := by
    rw [cutoff,Nat.cast_add,Nat.cast_one,← growth_pow m,pow_succ (growth m) 19]
    linarith [Nat.floor_le (by positivity : 0 ≤ growth m ^ 19),
      mul_le_mul_of_nonneg_left (by linarith : 2 ≤ growth m)
        (by positivity : 0 ≤ growth m ^ 19)]
  have ha : cutoff m ≤ m := by exact_mod_cast hu
  have hb : 8 ≤ cutoff m := by exact_mod_cast (by linarith : (8:ℝ) ≤ cutoff m)
  unfold threshold
  refine ⟨by omega,by omega,ht.trans ?_⟩
  exact_mod_cast (by omega : cutoff m ≤ 8*(cutoff m / 4))

theorem view_penalty (hm : 10 ≤ m) (hn : m-1 ≤ n) (hu : n ≤ m)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (ha : 1/gain ≤ growth m) :
    log n + 1 ≤ tilt n (smallRadius m) ∧
    (m:ℝ) * growth m / 8192 ≤ min ((n:ℝ)^2 * gain / 2)
      (threshold m * tilt n (smallRadius m)) := by
  have hp : 0 < n := by omega
  have he : (m:ℝ) ≤ 2*n := by exact_mod_cast (by omega : m ≤ 2*n)
  have ht : growth m ^ 2 / 1024 ≤ tilt n (smallRadius m) := by
    have hf := cutoff_tilt (show 0 < m by omega)
    unfold tilt at hf
    unfold tilt smallRadius
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (radius m))]
  have hx : 0 < growth m := by linarith
  constructor
  · have hy : log n ≤ log m := log_le_log (by positivity) (by exact_mod_cast hu)
    nlinarith
  apply le_min
  · have h₁ : growth m ^ 2 ≤ m := by
      rw [← growth_pow m]; exact pow_le_pow_right₀ (by linarith) (by decide)
    have h₂ : growth m ≤ (m:ℝ)*gain := by
      rw [div_le_iff₀ gain_pos] at ha
      linarith [mul_le_mul_of_nonneg_left ha hx.le,mul_le_mul_of_nonneg_right h₁ gain_pos.le]
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) he 2) gain_pos.le,
      mul_nonneg (sq_nonneg (n:ℝ)) gain_pos.le]
  · have hh := (threshold_bounds hm hg).2.2
    rw [← growth_pow m]
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (growth m)),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (threshold m))]

theorem view_scale (hm : 10 ≤ m) (hh : h < m) (hk : k+1 < m)
    {f : Placement m h} {s : Symbol m} (b : Fin k ↪ Allowed f s) :
    Mesh.mass (size f s) ^ rank (view b) ≤
      comparison m k h * (3*(m:ℝ)^3) * exp (2*m) := by
  let n := size f s
  have h₁ : m-1 ≤ n := by unfold n size; rw [allowed_card]; split <;> omega
  have h₂ : n ≤ m := by unfold n size; rw [allowed_card]; split <;> omega
  have hn : 0 < n := by omega
  have hp := mass_pos (show 0 < m by omega)
  have he : (m:ℝ) ≤ n+1 := by exact_mod_cast (by omega : m ≤ n+1)
  have ht : Mesh.mass n ≤ Mesh.mass m * exp (2/n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp.le)
    apply mass_ratio hn h₂ (by positivity)
    have hh : 1 ≤ (2:ℝ)/n + 1 := le_add_of_nonneg_left (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_self_pow₀ hh (by decide : 2 ≠ 0))
      (Nat.cast_nonneg _))
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]; linarith
  apply (pow_le_pow_left₀ (mass_pos hn).le ht (rank (view b))).trans
  rw [mul_pow,← exp_nat_mul]
  apply mul_le_mul ((pow_le_pow_of_le_one hp.le (mass_unit _) (view_rank hk b)).trans
    (comparison_bounds hh (by omega)).1) _ (exp_pos _).le
    (mul_nonneg (comparison_pos _ _ _).le (by positivity))
  rw [exp_le_exp]
  have hl : (rank (view b):ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast rank_le (view b)
  apply (mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 2/n)).trans
  rw [show (n:ℝ)^2*(2/n) = 2*n by field_simp]
  gcongr

theorem total_budget {B : ℝ} (hb : B ≤ growth m / 1000000)
    (hm : 10 ≤ m) (hu : n ≤ m) (hg : 10^16 ≤ growth m)
    (hl : log m ≤ growth m / 1000000) {a : ℝ} (ha : (m:ℝ)*growth m/8192 ≤ a) :
    (m:ℝ)^2 * (3*(m:ℝ)^3 * exp (2*m) * exp (allowance B (m^6) n - a)) ≤
      exp (-(m:ℝ)*growth m/16384) := by
  have hm' : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < m := by omega
  have hx := log_nonneg (show (1:ℝ) ≤ m by linarith)
  have ht : allowance B (m^6) n ≤ 13 * (growth m / 1000000) * m := by
    rw [allowance,Nat.cast_pow,log_pow]
    norm_num
    exact mul_le_mul (by linarith) (Nat.cast_le.mpr hu) (Nat.cast_nonneg _) (by linarith)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow,log_exp,log_exp,log_exp]
  norm_num
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hm' (show 0 ≤ growth m by linarith)]

end
end
end Sudoku.Rect
