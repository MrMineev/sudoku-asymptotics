module

public import Sudoku.RectanglePivot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large-energy Fourier tail at the comparison scale -/

namespace Sudoku.Rect
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ}

def average (ζ : ℂ) (q : ℕ) (g : Array m k → ℝ) :=
  (∑ w : Index m k → Fin q, g (phase ζ w)) / (q:ℝ)^Fintype.card (Index m k)

theorem shifts_bound (hm : 4 ≤ m) (hk : k < m) :
    (((m^6:ℕ):ℝ)^(k+1+m)) ≤ exp (12 * (m:ℝ)^2) := by
  have hp : 0 < m := by omega
  have hl : ((k+1+m:ℕ):ℝ) ≤ 2*m := by exact_mod_cast (show k+1+m ≤ 2*m by omega)
  have ht : log (((m^6:ℕ):ℝ)) ≤ 6*m := by
    rw [Nat.cast_pow,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by positivity : (0:ℝ) < m)]
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (by ring))

theorem scale_bound (hm : 4 ≤ m) (hh : h < m) (hk : k < m) :
    (Mesh.mass m * exp 8)^Fintype.card (Index m k) ≤
      comparison m k h * exp (12 * (m:ℝ)^2) := by
  have hp : 0 < m := by omega
  have he : (3 * (m:ℝ)^3) ≤ exp (4 * (m:ℝ)^2) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by norm_num) (by positivity),
      log_pow,log_exp]
    have hl : (4:ℝ) ≤ m := by exact_mod_cast hm
    norm_num
    nlinarith [log_le_sub_one_of_pos (by positivity : (0:ℝ) < m),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have hl : Fintype.card (Index m k) = (k+1)*m := by simp [Index]
  have hc : (((k+1)*m:ℕ):ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show (k+1)*m ≤ m^2 by rw [sq]; exact Nat.mul_le_mul_right _ hk)
  rw [hl,mul_pow,← exp_nat_mul]
  have ht := (pow_le_pow_of_le_one (Mesh.mass_pos hp).le (mass_unit m)
    (Nat.mul_le_mul_right m (Nat.le_succ k))).trans (comparison_bounds hh hk).1
  apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (comparison_pos _ _ _).le
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

theorem envelope_bound (hm : 1000000 ≤ m) (hh : h < m) (hk : k < m)
    (hz : IsPrimitiveRoot ζ (m^6)) :
    average ζ (m^6) (envelope (m := m) (k := k)) ≤
      comparison m k h * exp (24 * (m:ℝ)^2) := by
  have hp : 0 < m := by omega
  let _ : NeZero m := ⟨hp.ne'⟩
  have hq : 4*m < m^6 := by
    exact lt_of_lt_of_le (show 4*m < m^2 by nlinarith) (Nat.pow_le_pow_right hp (by decide))
  rw [average,div_le_iff₀ (by positivity)]
  refine (envelope_sum hz hp hk).trans ?_
  refine (mul_le_mul (shifts_bound (by omega) hk)
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ (exp_pos _).le) (scalar_bound hz hm hq) _)
      (pow_nonneg (sum_nonneg fun _ _ ↦ (exp_pos _).le) _) (exp_pos _).le).trans ?_
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (scale_bound (by omega) hh hk)
    (by positivity)) (exp_pos _).le).trans
  rw [show 24 * (m:ℝ)^2 = 12 * (m:ℝ)^2 + 12 * (m:ℝ)^2 by ring,exp_add]
  exact le_of_eq (by ring)

def far (m k : ℕ) : Set (Array m k) := {z | 65536 * (m:ℝ)^3 ≤ energy z}

theorem far_bound (hm : 1000000 ≤ m) (hh : h < m) (hk : k+1 < m)
    (hz : IsPrimitiveRoot ζ (m^6)) (f : Placement m h) :
    average ζ (m^6) ((far m k).indicator (fun z ↦ ‖integrand f z‖)) ≤
      comparison m k h * exp (-8 * (m:ℝ)^2) := by
  have hp : 0 < m := by omega
  have he (w : Index m k → Fin (m^6)) :
      (far m k).indicator (fun z ↦ ‖integrand f z‖) (phase ζ w) ≤
        exp (-32 * (m:ℝ)^2) * envelope (phase ζ w) := by
    by_cases hw : phase ζ w ∈ far m k
    · rw [Set.indicator_of_mem hw]
      have hu (e) : ‖phase ζ w e‖ = 1 := by simp [phase,hz.norm'_eq_one (by positivity)]
      apply (damping (by omega) hh hk hu f).trans
      rw [envelope,← exp_add,exp_le_exp]
      change 65536 * (m:ℝ)^3 ≤ energy (phase ζ w) at hw
      field_simp
      linarith
    · rw [Set.indicator_of_notMem hw,envelope]
      positivity
  apply le_trans (b := exp (-32 * (m:ℝ)^2) * average ζ (m^6) (envelope (m := m) (k := k)))
  · rw [average,average,← mul_div_assoc,mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun w _ ↦ he w) (by positivity)
  apply (mul_le_mul_of_nonneg_left (envelope_bound hm hh (by omega : k < m) hz)
    (exp_pos _).le).trans
  rw [mul_left_comm,← exp_add,show -32 * (m:ℝ)^2 + 24 * (m:ℝ)^2 = -8 * (m:ℝ)^2 by ring]

end
end
end Sudoku.Rect
