module

public import Sudoku.RectangleRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interpolating the two mesh laws on a large complex disc -/

namespace Sudoku.Rect
@[expose] public section
open Mesh AnalyticWeights Finset Metric Real
noncomputable section
variable {m k h μ : ℕ} {ζ t : ℂ} {s : ℝ}

def interpolate (ζ : ℂ) (μ : ℕ) (s : ℝ) (t : ℂ) (i : Fin (m^6)) :=
  Mesh.cellWeight ζ μ i + t * (trimLaw ζ μ s i - Mesh.cellWeight ζ μ i)

def blended (ζ : ℂ) (h : ℕ) (t : ℂ) (e : Index m k) :=
  interpolate (m := m) ζ (target m k h e) (siteRadius e) t

theorem interpolate_law (hz : IsPrimitiveRoot ζ (m^6)) (hm : 10^26 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hn : m ≤ μ) (hu : μ ≤ m^2) (hs : 0 < s) (hc : growth m ^ 2 ≤ 2*μ*s^2)
    (ht : ‖t‖ ≤ (m:ℝ)^10) :
    LocalLaw (meshPoint (q := m^6) ζ) (interpolate (m := m) ζ μ s t) 1 2 := by
  let _ : NeZero m := ⟨by omega⟩
  have hm' : 1 < m := by omega
  have hq : μ^2 < m^6 := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hu 2)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right hm' (by decide)
  have hp := trim_law hz (by omega) hn hu hq hg hl hs hc
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro i _
    rw [dist_eq_norm_sub]
    apply (norm_sub_le _ _).trans
    simp [meshPoint,hz.norm'_eq_one (NeZero.ne (m^6))]
    norm_num
  · have he : ∑ i : Fin (m^6), Mesh.cellWeight ζ μ i = 1 := by
      simpa [Mesh.cellWeight,meshPoint,← sum_div,Mesh.moment,cellAverage] using
        moment_zero (by omega) hz hq
    simp only [interpolate,sum_add_distrib,← mul_sum,sum_sub_distrib,he,hp.mass,sub_self,
      mul_zero,add_zero]
  have he : (∑ i : Fin (m^6), ‖trimLaw ζ μ s i - Mesh.cellWeight ζ μ i‖) ≤ perturbCost m := by
    have hv := weighted_trim hz (by omega) hn hu hq hg hl hs hc (fun _ ↦ 1)
      (by simp) (fun _ _ ↦ one_le_exp_iff.mpr (by positivity))
      (fun _ _ ↦ one_le_exp_iff.mpr (by positivity))
    simpa only [mul_one,norm_sub_rev (Mesh.cellWeight _ _ _)] using hv
  have hb : (m:ℝ)^10 * perturbCost m ≤ 1 := by
    have hpos : 0 < m := by omega
    rw [perturbCost,show (m:ℝ)^10 = exp (10*log m) by
      simpa [log_pow] using (exp_log (by positivity : 0 < (m:ℝ)^10)).symm]
    rw [show (5:ℝ) = exp (log 5) by rw [exp_log (by norm_num)],
      ← exp_add,← exp_add,exp_le_one_iff]
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have hv : ∑ i : Fin (m^6), ‖Mesh.cellWeight ζ μ i‖ ≤ 2 :=
    cell_variation hz (by omega) (by nlinarith)
  unfold interpolate
  apply (sum_le_sum fun i _ ↦ norm_add_le _ _).trans
  simp only [norm_mul,sum_add_distrib,← mul_sum]
  linarith [mul_le_mul ht he (by positivity) (by positivity)]

theorem short_radial (hm : 10^26 ≤ m) (ha : t ∈ closedBall (0:ℂ) (1/m:ℝ)) :
    RadialDisc m k 2 2 t := by
  rw [mem_closedBall,dist_zero_right] at ha
  have hl : 10^26 ≤ (m:ℝ) := by exact_mod_cast hm
  have ht := ha.trans (one_div_le_one_div_of_le (by norm_num) hl)
  refine ⟨by linarith,by linarith,?_⟩
  have hk : ((m-k:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m k
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity))
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ha
      (by norm_num : (0:ℝ) ≤ 64*2)) 2) (sq_nonneg _) (by positivity)).trans
  have hp : 0 < m := by omega
  field_simp
  linarith

theorem blend_split (ζ : ℂ) (h : ℕ) (t : ℂ) :
    blended (m := m) (k := k) ζ h t =
      combine (fun _ ↦ interpolate ζ (rowMean m k h) (rowRadius m k) t)
        (fun _ ↦ interpolate ζ m (radius m) t) := by
  funext e; rcases e with ⟨_|i,j⟩ <;> rfl

theorem blend_bound (hz : IsPrimitiveRoot ζ (m^6)) (hm : 10^26 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) (f : Placement m h) (ht : ‖t‖ ≤ (m:ℝ)^10) :
    ‖jetSix (jet (rayMean f ζ (blended (k := k) ζ h t)))‖ ≤ 7*(m:ℝ)^8 := by
  have hp : 0 < m := by omega
  have ho := interpolate_law hz hm hg hl le_rfl (by nlinarith : m ≤ m^2)
    (by unfold radius growth; positivity : 0 < radius m) (by
      rw [← site_scale hp]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
        (sq_nonneg (radius m))]) ht
  obtain ⟨hn,hu,_⟩ := rowMean_bounds hh hk
  have hd := interpolate_law hz hm hg hl hn hu (rowRadius_pos (by omega : k < m))
    (row_concentration hh hk) ht
  have he (e : Index m k) : ∑ i, blended ζ h t e i = 1 := by
    rcases e with ⟨_|i,j⟩
    · exact hd.mass
    exact ho.mass
  rw [← logSix_eq (rayMean_analytic (by omega) hh (by omega) _ _ _)
    (rayMean_zero hh (by omega) f ζ he),blend_split,rayMean_joint]
  obtain ⟨L,h₀,hL⟩ := joint_log (by omega) hh (by omega : k < m) ho hd
    (fun _ ha ↦ short_radial hm ha) f
  exact logSix_bound hp h₀ hL

def fullJet (k : ℕ) (f : Placement m h) (ζ : ℂ) :=
  jet (rayMean f ζ (fullProduct (q := m^6) (k := k) ζ h))

theorem jet_gap (hz : IsPrimitiveRoot ζ (m^6)) (hm : 10^26 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) (f : Placement m h) :
    ‖logSix (peak k f ζ) - jetSix (fullJet k f ζ)‖ ≤ 14/(m:ℝ)^2 := by
  let J := fun t ↦ jet (rayMean f ζ (blended (k := k) ζ h t))
  have hj : Differentiable ℂ (fun t ↦ jetSix (J t)) := by
    apply jetSix_diff
    apply rayMean_jet_diff (by omega) hh (by omega : k < m)
    exact fun _ _ ↦ (differentiable_id.mul_const _).const_add _
  have hR : 2 ≤ (m:ℝ)^10 := (show (2:ℝ) ≤ m by exact_mod_cast (show 2 ≤ m by omega)).trans
    (le_self_pow₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by decide : 10 ≠ 0))
  have he := taylor_error hR hj.differentiableOn (fun t ht ↦ blend_bound hz hm hg hl hh hk f
    (by rw [mem_sphere,dist_zero_right] at ht; exact ht.le)) 1
  have h₀ : J 0 = fullJet k f ζ := by
    have hzero : blended (m := m) (k := k) ζ h 0 = fullProduct ζ h := by
      funext e i; simp [blended,interpolate,fullProduct]
    unfold J fullJet
    rw [hzero]
  have h₁ : jetSix (J 1) = logSix (peak k f ζ) := by
    have hone : blended (m := m) (k := k) ζ h 1 = nearProduct ζ h := by
      funext e i; simp [blended,interpolate,site_trim]
    obtain ⟨ho,hd⟩ := peak_laws hz (by omega) hg hl hh hk
    have hp (e : Index m k) : ∑ i : Fin (m^6), nearProduct ζ h e i = 1 := by
      rcases e with ⟨_|i,j⟩
      · exact hd.mass
      exact ho.mass
    unfold J
    rw [hone,← logSix_eq (rayMean_analytic (by omega) hh (by omega) _ _ _)
      (rayMean_zero hh (by omega) f ζ hp)]
    exact congrArg logSix (rayMean_joint f ζ (nearLaw ζ m)
      (trimLaw ζ (rowMean m k h) (rowRadius m k)))
  simp only [sum_range_one,coeffAtZero,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,
    div_one,h₀,h₁,pow_one] at he
  have hp : 0 < m := by omega
  exact he.trans_eq (by field_simp; norm_num)

end
end
end Sudoku.Rect
