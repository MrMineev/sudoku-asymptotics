module

public import Sudoku.RadialTail
public import Sudoku.RectangleTruncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Six coefficients suffice for the continued logarithm -/

namespace Sudoku.Rect
@[expose] public section
open Finset Metric Mesh Filter Topology
noncomputable section
variable {m k : ℕ}

def rowRadius (m k : ℕ) := radius m / Real.sqrt ((m-k:ℕ):ℝ)

def logRadius (m : ℕ) := growth m ^ 9 / 10^13

def logError (m : ℕ) := (m:ℝ)^2 * (logRadius m)⁻¹ ^ 7 * 2

def logSix (F : ℂ → ℂ) := ∑ i ∈ range 7, coeffAtZero (fun a ↦ Complex.log (F a)) i

theorem rowRadius_pos (hk : k < m) : 0 < rowRadius m k := by
  have hm : 0 < m := by omega
  have hw : 0 < m-k := by omega
  unfold rowRadius radius growth
  positivity

theorem rowRadius_sq (hk : k < m) :
    ((m-k:ℕ):ℝ) * rowRadius m k ^ 2 = radius m ^ 2 := by
  have hw : 0 < m-k := by omega
  rw [rowRadius,div_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem rowRadius_le (hk : k < m) : rowRadius m k ≤ radius m := by
  have hw : (1:ℝ) ≤ ((m-k:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m-k by omega)
  apply div_le_self (by unfold radius growth; positivity)
  simpa using Real.sqrt_le_sqrt hw

theorem logRadius_large (hg : 10^16 ≤ growth m) : 2 ≤ logRadius m := by
  unfold logRadius
  linarith [le_self_pow₀ (show 1 ≤ growth m by linarith) (by decide : 9 ≠ 0)]

theorem logError_small : Tendsto (fun m : ℕ ↦ (m:ℝ)*logError m) atTop (𝓝 0) := by
  have ht : Tendsto growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  have hu := ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp ht).inv_tendsto_atTop.const_mul
    (2*((10:ℝ)^13)^7)
  rw [mul_zero] at hu
  refine hu.congr' ?_
  filter_upwards [growth_large] with m hg
  have hp : 0 < growth m := by linarith [hg.1]
  change 2*((10:ℝ)^13)^7 * (growth m ^ 3)⁻¹ = _
  unfold logError logRadius
  rw [← growth_pow m]
  field_simp

theorem log_tail (hg : 10^16 ≤ growth m) {F L : ℂ → ℂ} (h₀ : L 0 = 0)
    (h : ∀ a ∈ closedBall (0:ℂ) (logRadius m), DifferentiableAt ℂ L a ∧
      ‖L a‖ ≤ (m:ℝ)^2 ∧ Complex.exp (L a) = F a) :
    ∃ E : ℂ, ‖E‖ ≤ logError m ∧ F 1 = Complex.exp (logSix F + E) := by
  have hr := logRadius_large hg
  have hp : 0 < logRadius m := by linarith
  have hc := (h 0 (mem_closedBall_self hp.le)).1.continuousAt
  have ht : ∀ᶠ a in 𝓝 0, ‖L a‖ < Real.pi :=
    hc.norm.eventually (gt_mem_nhds (by simpa [h₀] using Real.pi_pos))
  have he : L =ᶠ[𝓝 0] fun a ↦ Complex.log (F a) := by
    filter_upwards [ht,closedBall_mem_nhds (0:ℂ) hp] with a ha hu
    have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt ha)
    rw [← (h a hu).2.2,Complex.log_exp hi.1 hi.2.le]
  refine ⟨L 1 - logSix F,?_,?_⟩
  · have hu : logSix F = ∑ i ∈ range 7, coeffAtZero L i :=
      sum_congr rfl fun i _ ↦ by rw [coeffAtZero,coeffAtZero,he.iteratedDeriv_eq i]
    rw [hu]
    exact taylor_error hr (fun a ha ↦ (h a ha).1.differentiableWithinAt)
      (fun a ha ↦ (h a (sphere_subset_closedBall ha)).2.1) 7
  rw [add_sub_cancel]
  exact (h 1 (by simp; linarith)).2.2.symm

end
end
end Sudoku.Rect
