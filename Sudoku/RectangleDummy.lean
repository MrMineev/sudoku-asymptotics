module

public import Sudoku.RectangleColumns
public import Sudoku.ScaledAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The logarithmic derivative after averaging the ordinary rows -/

namespace Sudoku.Rect
@[expose] public section
open Finset Metric AnalyticWeights
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {a : ℂ} {x p : Fin q → ℂ} {v : Fin m → ℂ} {r : ℝ}

theorem ordinary_analytic (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (ha : ‖a‖*(64*r) ≤ 1/10^8) (hv : Small v) (f : Placement m h)
    {z : Ordinary m k → ℂ} (hz : inside 1 r z) :
    AnalyticAt ℂ (fun u ↦ ordinary f a u z) v := by
  have he (e : Index m k) : AnalyticAt ℂ (fun u ↦ slice a u z e) v := by
    rcases e with ⟨_|i,j⟩
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j).analyticAt v
    · exact analyticAt_const
  have hd (d : Index m k → ℕ) : AnalyticAt ℂ (fun u ↦ monomial (slice a u z) d) v :=
    analyticAt_fun_prod _ fun e _ ↦ (he e).fun_pow _
  have hn := near_nonzero hm hh hk (z := slice a v z)
    (fun e ↦ by linarith [slice_near ha hv hz e]) f
  unfold ordinary ratio generating psi tablePoly
  refine AnalyticAt.fun_div ?_ ?_ hn.2
  · simp_rw [div_eq_mul_inv]
    exact (analyticAt_fun_sum _ fun _ _ ↦ hd _).fun_mul analyticAt_const
  exact analyticAt_const.fun_mul (analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.fun_mul (hd _))

theorem ordinaryAvg_analytic (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hp : LocalLaw x p 1 r) (ha : ‖a‖*(64*r) ≤ 1/10^8) (hv : Small v)
    (f : Placement m h) : AnalyticAt ℂ (ordinaryAvg k f a x p) v := by
  unfold ordinaryAvg partialAvg
  let _ : DecidableEq (Ordinary m k) := fun i j ↦ Classical.propDecidable (i = j)
  apply analyticAt_fun_sum
  intro t _
  by_cases ht : (∏ i, p (t i)) = 0
  · simp only [ht,zero_mul]
    exact analyticAt_const
  apply analyticAt_const.fun_mul
  apply ordinary_analytic hm hh hk ha hv
  intro i
  simp only [fixCells,mem_univ,ite_true]
  exact hp.mem (fun h ↦ ht (prod_eq_zero (mem_univ i) h))

theorem dummy_stationary (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hp : LocalLaw x p 1 r) (ha : ‖a‖*(64*r) ≤ 1/10^8) (f : Placement m h) (j : Fin m) :
    fderiv ℂ (ordinaryAvg k f a x p) 1 (axis j) = 0 := by
  have h₁ : Small (1 : Fin m → ℂ) := by intro i; simp
  apply symmetric_gradient (ordinaryAvg_analytic hm hh hk hp ha h₁ f).differentiableAt
    (fun σ ↦ ordinaryAvg_columns σ k f a x p) _ j
  intro d hd
  simpa using ordinaryAvg_scale hh hk f a x p 1 hd

theorem small_ball (hv : v ∈ ball (1 : Fin m → ℂ) (1/10^9)) : Small v := by
  rw [mem_ball,dist_eq_norm_sub] at hv
  intro j
  refine (norm_le_pi_norm (v-1) j).trans ?_
  linarith

theorem dummy_slope (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hp : LocalLaw x p 1 r) (ha : ‖a‖*(64*r) ≤ 1/10^8) (f : Placement m h)
    (j : Fin m) (hv : v ∈ ball (1 : Fin m → ℂ) (1/10^9)) :
    ‖logSlope (ordinaryAvg k f a x p) j v‖ ≤ 2*10^18*((m-k:ℕ):ℝ) * ‖v-1‖ := by
  let w : ℝ := ((m-k:ℕ):ℝ)
  have hw : 1 ≤ w := by unfold w; exact_mod_cast (show 1 ≤ m-k by omega)
  have hw' : 0 < w := by linarith
  let R := 1/(10^9*w)
  have hr : 0 < R := by unfold R; positivity
  have hb (u : Fin m → ℂ) (hu : u ∈ ball (1 : Fin m → ℂ) (1/10^9)) :
      ‖logSlope (ordinaryAvg k f a x p) j u‖ ≤ 2/R := by
    have he (t : ℂ) (ht : t ∈ closedBall (0:ℂ) R) : ‖t‖ ≤ R := by
      simpa [mem_closedBall] using ht
    have hs (t : ℂ) (ht : t ∈ closedBall (0:ℂ) R) : Small (u + t • axis j) := by
      have ht' := (he t ht).trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^9)
        (le_mul_of_one_le_right (by norm_num) hw))
      rw [mem_ball,dist_eq_norm_sub] at hu
      intro i
      have hi : ‖u i-1‖ < 1/10^9 := (norm_le_pi_norm (u-1) i).trans_lt hu
      by_cases hij : i = j
      · subst i
        simp only [Pi.add_apply,Pi.smul_apply,axis,Pi.single_eq_same,
          smul_eq_mul,mul_one,add_sub_right_comm]
        exact (norm_add_le _ _).trans (by linarith)
      · simpa [axis,Pi.single_apply,hij] using (show ‖u i-1‖ ≤ 1/10^8 by linarith)
    apply axis_bound hr (ordinaryAvg_ne hm hh hk hp ha (small_ball hu) f) j
      (fun t ht ↦ (ordinaryAvg_analytic hm hh hk hp ha (hs t ht) f).differentiableAt)
    intro t ht
    apply dummy_change hm hh hk hp ha (hs t ht) (small_ball hu)
    have hx : ∑ i, ‖(u + t • axis j) i - u i‖ = ‖t‖ := by
      rw [sum_eq_single j]
      · simp [axis]
      · intro i _ hi; simp [axis,hi]
      · simp
    rw [hx]
    apply (mul_le_mul_of_nonneg_left (he t ht) hw'.le).trans
    unfold R
    field_simp
    norm_num
  apply (slope_schwarz j (fun _ hu ↦ ordinaryAvg_analytic hm hh hk hp ha (small_ball hu) f)
    (fun _ hu ↦ ordinaryAvg_ne hm hh hk hp ha (small_ball hu) f)
    (dummy_stationary hm hh hk hp ha f j) hb hv).trans_eq
  change 2 / R / (1/10^9) * ‖v-1‖ = 2*10^18*w*‖v-1‖
  unfold R
  field_simp

theorem dummy_gradient (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hp : LocalLaw x p 1 r) (ha : ‖a‖*(64*r) ≤ 1/10^8) (f : Placement m h) :
    GradientBound (ordinaryAvg k f a x p) (2*10^18*((m-k:ℕ):ℝ)) (1/10^9) where
  nonneg := by positivity
  diff _ hu := (ordinaryAvg_analytic hm hh hk hp ha (small_ball hu) f).differentiableAt
  nz _ hu := ordinaryAvg_ne hm hh hk hp ha (small_ball hu) f
  bound _ hu j := dummy_slope hm hh hk hp ha f j hu

theorem dummy_quadratic (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hp : LocalLaw x p 1 r) (ha : ‖a‖*(64*r) ≤ 1/10^8) (f : Placement m h)
    (hv : ∀ i, ‖v i-1‖ < 1/10^9) :
    ‖ordinaryAvg k f a x p v‖ ≤ ‖ordinaryAvg k f a x p 1‖ *
      Real.exp (2*10^18*((m-k:ℕ):ℝ) * ∑ i, ‖v i-1‖^2) :=
  (dummy_gradient hm hh hk hp ha f).quadratic hv

end
end
end Sudoku.Rect
