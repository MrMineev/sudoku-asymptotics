module

public import Sudoku.RectangleFew
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A mesh bound on the scale of the degree cutoff, including one free deletion -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Filter Network Network.Masking Pinning
open scoped Classical
noncomputable section
variable {m k h : ℕ}

def tariff (m : ℕ) := (1 + 2 * log (3*m)) / m

def allowancePool (z : Cell m → ℂ) :=
  exp (tariff m * (m:ℝ)^2 - smallLimit m / 8) * pool (tariff m) z

theorem tariff_small : ∀ᶠ m : ℕ in atTop, tariff m ≤ 1/8192 := by
  filter_upwards [Mesh.log_small (by norm_num : (0:ℝ) < 1/32768),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16384*(1+2*log 3))),
    eventually_ge_atTop 1] with m hl hb hm
  rw [tariff,div_le_iff₀ (by positivity),log_mul (by norm_num) (by positivity)]
  linarith

theorem cutoff_budget (B : ℝ) : ∀ᶠ m : ℕ in atTop,
    tariff m * (m:ℝ)^2 - smallLimit m / 8 + ((1+B+10*log m)*m + 6*m) ≤ -(m:ℝ) := by
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.02)).bound
    (by norm_num : (0:ℝ) < 1/256)
  have hu := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.02)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
    hu.eventually (eventually_ge_atTop (16*(10+B+2*log 3))),
    eventually_ge_atTop 1] with m hl hu hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  change 16*(10+B+2*log 3) ≤ (m:ℝ) ^ (0.02:ℝ) at hu
  change ‖log m‖ ≤ 1/256 * ‖(m:ℝ) ^ (0.02:ℝ)‖ at hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hm'),
    abs_of_nonneg (by positivity)] at hl
  have he : (m:ℝ) ^ (0.02:ℝ) * m < smallLimit m + (1:ℝ) := by
    rw [← rpow_add_one hp.ne',show (0.02:ℝ)+1=1.02 by norm_num]
    exact Nat.lt_floor_add_one _
  rw [tariff,log_mul (by norm_num) hp.ne',sq,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  linarith [mul_le_mul_of_nonneg_right hl hp.le,mul_le_mul_of_nonneg_right hu hp.le,
    mul_nonneg (rpow_nonneg hp.le (0.02:ℝ)) hp.le]

theorem degree_mesh : ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ (e : Fin k ↪ Fin m) (ζ : ℂ), IsPrimitiveRoot ζ (m^4) →
      (∑ w : Index m k → Fin (m^4), allowancePool (unfoldRows e (phase ζ w))) /
        ((m^4:ℕ):ℝ)^Fintype.card (Index m k) ≤ prob m k h * exp (-(m:ℝ)) := by
  obtain ⟨B,hB,ht⟩ := compressed_lifted
  filter_upwards [cutoff_budget B,mass_balance,eventually_ge_atTop 4]
    with m hc hb hm k h hh hp hk e ζ hz
  have hm' : 0 < m := by omega
  have hs := pool_budget_at (η := tariff m) hm' hB (by
    intro n hn
    apply (minor_mass_change hm' hn).trans_eq
    unfold tariff
    congr 2
    field_simp)
  unfold allowancePool
  rw [← mul_sum,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (projection_pool_at hm ht hs ζ hz k e) (exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb k h hh hp hk)
    (exp_pos _).le) (exp_pos _).le).trans
  have hpr : 0 ≤ prob m k h := by rw [prob,dite_eq_left hh.le]; dsimp; positivity
  rw [mul_assoc,mul_left_comm,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hpr

def DegreePhase (f : Placement m h) (hk : k ≤ m) (w : Array m k)
    (P : Finset (Marks m k)) :=
  ∃ c : Centre m k, size P (∑ σ, atPhase (permuted f σ) 1 w c) ≤
    Fintype.card (BoxOrder m h) * ((multiplicity m k h:ℝ) *
      allowancePool (unfoldRows (slotMap hk) w))

def window (m k : ℕ) := (largeMarks m k).filter fun p ↦ total p ≤ m^2
def upper (m k : ℕ) := (largeMarks m k).filter fun p ↦ ¬total p ≤ m^2

def PhaseEstimate (P : ∀ m k, Finset (Marks m k)) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → (hk : k+1 < m) →
    ∀ (f : Placement m h) (w : Array m k), (∀ e, ‖w e‖ = 1) →
      DegreePhase f (Nat.le_of_succ_le hk.le) w (P m k)

theorem level_of_phase {P : ∀ m k, Finset (Marks m k)} (s : PhaseEstimate P)
    (hc : ∀ m k, ClosedDegrees (P m k)) :
    ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m → ∀ f : Placement m h,
      ∑ p ∈ P m k, rms (read f p)^2 ≤ exp (-(m:ℝ))^2 := by
  filter_upwards [s,degree_mesh,eventually_ge_atTop 4] with m hs ht hm k h hh hp hk f
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((m^4 : ℕ) : ℂ))
  have hz : IsPrimitiveRoot ζ (m^4) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hq : m^2 < m^4 := Nat.pow_lt_pow_right (by omega) (by decide)
  choose c ha using fun w : Index m k → Fin (m^4) ↦ hs k h hh hp hk f
    (phase ζ w) (fun e ↦ by simp [phase,hz.norm'_eq_one (by positivity)])
  have hf := frame_bound hz hq f 1 c _ (hc m k)
  simp only [measured_one] at hf
  apply hf.trans
  exact transform_orders hh (by omega) f _ _ ζ c _ ha (ht k h hh hp hk _ ζ hz)

theorem degree_of_phase (lo : PhaseEstimate window) (hi : PhaseEstimate upper) :
    DegreeEstimate := by
  have he (m k : ℕ) (p r : Marks m k) (h : degree r = degree p) : total r = total p :=
    sum_congr rfl fun i _ ↦ congrArg Fin.val (congrFun h i)
  have hl := level_of_phase lo (by
    intro m k p hp r hr
    exact mem_filter.mpr ⟨closed_large p (mem_filter.mp hp).1 r hr,
      (he m k p r hr).trans_le (mem_filter.mp hp).2⟩)
  have hu := level_of_phase hi (by
    intro m k p hp r hr
    exact mem_filter.mpr ⟨closed_large p (mem_filter.mp hp).1 r hr,
      fun h ↦ (mem_filter.mp hp).2 ((he m k p r hr).symm.trans_le h)⟩)
  filter_upwards [hl,hu,eventually_ge_atTop 1] with m hl hu hm k h hh hp hk f
  rw [degreeTail,← sum_filter_add_sum_filter_not _ (fun p ↦ total p ≤ m^2)]
  apply (add_le_add (hl k h hh hp hk f) (hu k h hh hp hk f)).trans
  rw [sq,← add_mul]
  apply mul_le_of_le_one_left (exp_pos _).le
  rw [exp_neg,← two_mul,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp m,show (1:ℝ) ≤ m by exact_mod_cast hm]

end
end
end Sudoku.Rect.Stack
