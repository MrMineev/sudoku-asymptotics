module

public import Sudoku.RectangleBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The entire outer error for partial stack balance -/

namespace Sudoku.Rect
@[expose] public section
open Real Filter Finset
open scoped Classical
noncomputable section

theorem view_tail_sum : ∀ᶠ m : ℕ in atTop, ∀ k h : ℕ, h < m → k+1 < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^6) → ∀ (f : Placement m h) (b : Draw f k),
    average ζ (m^6) (fun z ↦ ∑ s, viewTail b (smallRadius m) (threshold m) z s) ≤
      comparison m k h * exp (-(m:ℝ)*Mesh.growth m/16384) := by
  obtain ⟨B,_,ht⟩ := Mesh.compressed_tail
  obtain ⟨M,hM⟩ := eventually_atTop.mp ht
  have hg : Tendsto Mesh.growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Mesh.growth_large,hg.eventually (eventually_ge_atTop (1/Mesh.gain)),
    hg.eventually (eventually_ge_atTop (1000000*B)),eventually_ge_atTop (M+10)]
    with m hl ha hb hm k h hh hk ζ hz f b
  have hp : 0 < m := by omega
  have hq : 16*m^2 ≤ m^6 := by
    rw [show m^6 = m^4*m^2 by ring]
    exact Nat.mul_le_mul_right _ (by
      apply le_trans (b := 10^4) (by decide)
      gcongr; omega)
  let T (s : Symbol m) (z : Array m k) := viewTail b (smallRadius m) (threshold m) z s
  have hc (s) : (m:ℝ)^2 * average ζ (m^6) (T s) ≤
      comparison m k h * exp (-(m:ℝ)*Mesh.growth m/16384) := by
    let n := size f s
    have hn : m-1 ≤ n := by unfold n size; rw [allowed_card]; split <;> omega
    have hu : n ≤ m := by unfold n size; rw [allowed_card]; split <;> omega
    have hq' : 16*n^2 ≤ m^6 := by apply le_trans _ hq; gcongr
    obtain ⟨hv,hw⟩ := view_penalty (by omega) hn hu hl.1 hl.2 ha
    have hr : 0 ≤ smallRadius m := by unfold smallRadius Mesh.radius Mesh.growth; positivity
    have he := hM n (by omega) _ hq' ζ hz _ (view (b s)) _ (threshold m) hr hv
    apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (view_scale (by omega) hh hk (b s)) (exp_pos _).le) (sq_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (total_budget (B := B) (by linarith)
      (by omega) hu hl.1 hl.2 hw) (comparison_pos _ _ _).le)
    exact le_of_eq (by ring)
  rw [average,sum_comm,sum_div]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (m:ℝ)^2)
  rw [mul_sum]
  apply (sum_le_sum fun s _ ↦ hc s).trans_eq
  simp [Symbol]

theorem absolute_outer : ∀ᶠ m : ℕ in atTop, ∀ k h : ℕ, h < m → k+1 < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^6) → ∀ f : Placement m h,
    average ζ (m^6) ((region m k)ᶜ.indicator (fun z ↦ ‖integrand f z‖)) ≤
      comparison m k h * exp (-(m:ℝ)*Mesh.growth m/16384) := by
  filter_upwards [view_tail_sum,Mesh.growth_large,eventually_ge_atTop 10]
    with m hv hl hm k h hh hk ζ hz f
  have hp : 0 < m := by omega
  obtain ⟨b,_⟩ := generating_permanents (by omega : k < m) f (1 : Array m k)
  obtain ⟨hK,hL,_⟩ := threshold_bounds hm hl.1
  have he (w : Index m k → Fin (m^6)) :
      (region m k)ᶜ.indicator (fun z ↦ ‖integrand f z‖) (phase ζ w) ≤
        ∑ s, viewTail b (smallRadius m) (threshold m) (phase ζ w) s :=
    outer_product hh hk (fun e ↦ by simp [phase,hz.norm'_eq_one (by positivity)])
      hK hL (by unfold smallRadius; linarith) b
  exact (div_le_div_of_nonneg_right (sum_le_sum fun w _ ↦ he w) (by positivity)).trans
    (hv k h hh hk ζ hz f b)

theorem central_error : ∀ᶠ m : ℕ in atTop, ∀ k h : ℕ, h < m → k+1 < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^6) → ∀ f : Placement m h,
    ‖(prob m k h : ℂ) - (comparison m k h : ℂ) *
      poisson ζ (m^6) h ((region m k).indicator (ratio f))‖ ≤
      comparison m k h * exp (-(m:ℝ)*Mesh.growth m/16384) := by
  filter_upwards [absolute_outer,Mesh.growth_large,eventually_ge_atTop 2] with m ht hg hm k h hh hk ζ hz f
  rw [poisson_comparison hm hg.1 hz (Nat.pow_lt_pow_right hm (by decide : 5 < 6)) hh hk f,
    add_sub_cancel_left,mass,norm_div,norm_pow,Complex.norm_natCast]
  apply le_trans _ (ht k h hh hk ζ hz f)
  unfold average
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sum_le _ _).trans_eq
  apply sum_congr rfl
  intro w _
  by_cases he : phase ζ w ∈ region m k <;> simp [he]

end
end
end Sudoku.Rect
