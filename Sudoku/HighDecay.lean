module

public import Sudoku.ReturnWalk
import Sudoku.DeletionCost
import Mathlib.Tactic.FieldSimp

/-! # Subexponential fourth trace and exponential decay at high symbol degree -/

namespace Sudoku.SymbolAction
@[expose] public section
open Matching Mesh Real Filter Matrix Network.Letters
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem scale_upper (hm : 0 < m) :
    scale m ≤ 3 * (m:ℝ)^2 * exp 1 ^ (m^2) := by
  have h := mass_lower (show 0 < m^2 by positivity)
  rw [Mesh.mass,Nat.cast_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at h
  rw [scale,div_le_iff₀ (by positivity)]
  apply h.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (factorial_lower m) m) 2) (by positivity))
  rw [← pow_mul,← pow_mul,← mul_assoc m m 2,← sq m,
    pow_mul _ (m^2) 2,div_pow,div_pow,pow_right_comm (m:ℝ) 2 (m^2)]
  field_simp
  exact le_rfl

private theorem loose_cost (hm : 0 < m) {δ R : ℝ} (hr : 1 ≤ R)
    (hl : log m ≤ δ * m) (hc : log 3 + log R ≤ δ * m) :
    scale m * ((R * m)^m * exp (4*δ-1)^(m^2)) ≤ exp (8*δ*m^2) := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 0 ≤ log m := log_nonneg hm'
  have h₂ : 0 ≤ log 3 := log_nonneg (by norm_num)
  apply (mul_le_mul_of_nonneg_right (scale_upper hm) (by positivity)).trans
  rw [← log_le_log_iff (by positivity) (by positivity)]
  repeat first | rw [log_mul (by positivity) (by positivity)] | rw [log_pow] | rw [log_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hm' h₁,mul_le_mul_of_nonneg_right hm' h₂]

theorem fourth_trace_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, fourthTrace m ≤ exp (ε * (m:ℝ)^2) := by
  let δ := ε / 8
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge (1 / δ)
  rw [div_le_iff₀' hd] at hk
  let R := tilt δ k
  have hr : 1 ≤ R := one_le_pow₀ (by simp; positivity)
  have ht : Tendsto (fun m : ℕ ↦ δ * (m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  filter_upwards [eventually_gt_atTop 0,log_small hd,
    ht.eventually (eventually_ge_atTop (R+R/δ)),
    ht.eventually (eventually_ge_atTop (log 3+log R))] with m hm hl hb hc
  apply (trace_bound hd hk hb).trans
  exact (loose_cost hm hr hl hc).trans_eq (by rw [show 8*δ = ε by unfold δ; ring])

theorem high_decay {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ t : ℕ, a * (m:ℝ)^2 ≤ t → t ≤ m^2 →
      ∀ v : X m → ℝ, layer m t *ᵥ v = v →
        ((transition m)^2 *ᵥ v) ⬝ᵥ ((transition m)^2 *ᵥ v) ≤
          exp (-c * (m:ℝ)^2) * (v ⬝ᵥ v) := by
  let b := min (a/4) (1/12)
  have hb : 0 < b := by unfold b; positivity
  let c := b * log 2 / 2
  have hc : 0 < c := by
    have := log_pos (show (1:ℝ) < 2 by norm_num)
    unfold c
    positivity
  refine ⟨c,hc,?_⟩
  have ht : Tendsto (fun m : ℕ ↦ b * (m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  filter_upwards [fourth_trace_small hc,eventually_ge_atTop 6,
    ht.eventually (eventually_ge_atTop 1)] with m htr hm hbm t hl hu v hv
  let k := ⌈b * (m:ℝ)^2⌉₊
  have hk : b * (m:ℝ)^2 ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) < b * (m:ℝ)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hkt : 2*k ≤ t := by
    have h₁ := mul_le_mul_of_nonneg_right (show b ≤ a/4 from min_le_left _ _) (sq_nonneg (m:ℝ))
    have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ b*m from hbm) (Nat.cast_nonneg m)
    have : (2:ℝ)*k ≤ t := by linarith
    exact_mod_cast this
  have hkm : 6*k + m ≤ m^2 := by
    have h₁ := mul_le_mul_of_nonneg_right (show b ≤ 1/12 from min_le_right _ _) (sq_nonneg (m:ℝ))
    have : (6:ℝ)*k + m ≤ (m:ℝ)^2 := by nlinarith
    exact_mod_cast this
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
  apply (high_transition hv hu hkt hkm).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  apply htr.trans
  rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul,← exp_add,exp_le_exp]
  unfold c
  linarith [mul_le_mul_of_nonneg_right hk (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end
end
end Sudoku.SymbolAction
