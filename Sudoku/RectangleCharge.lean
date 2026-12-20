module

public import Sudoku.RectangleCleanPivot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging a gauge-invariant ratio to the actual Poisson coordinates -/

namespace Sudoku.Rect
@[expose] public section
open Finset Real Mesh
open scoped Classical
noncomputable section
variable {m k h K : ℕ} {ρ : ℝ} {z : Array m k}

def pivotGauge (z : Array m k) (e : Index m k) : Line m k → ℂ :=
  Sum.elim (fun r ↦ (z (r,e.2))⁻¹) (fun c ↦ z e * (z (e.1,c))⁻¹)

theorem pivot_diff (hu : ∀ e, ‖z e‖ = 1) (e d : Index m k) :
    ‖gauge (pivotGauge z e) z d - 1‖ =
      ‖z e * z d - z (d.1,e.2)*z (e.1,d.2)‖ := by
  have hn (i) : z i ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  have he : gauge (pivotGauge z e) z d - 1 =
      (z e * z d - z (d.1,e.2)*z (e.1,d.2))/(z (d.1,e.2)*z (e.1,d.2)) := by
    rw [gauge_apply]
    simp only [pivotGauge,Sum.elim_inl,Sum.elim_inr]
    field_simp [hn]
  rw [he,norm_div,norm_mul,hu,hu,one_mul,div_one]

theorem pivot_cancel (hu : ∀ e, ‖z e‖ = 1) (a : Line m k → ℂ) (ha : ∀ l, a l ≠ 0)
    (e : Index m k) :
    gauge (pivotGauge (gauge a z) e) (gauge a z) = gauge (pivotGauge z e) z := by
  have hn (i) : z i ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  funext d
  simp only [gauge_apply,pivotGauge,Sum.elim_inl,Sum.elim_inr]
  field_simp [ha,hn]

theorem raw_gauge (hm : 0 < m) (hk : k < m) (hu : ∀ e, ‖z e‖ = 1)
    (hs : 4*K ≤ m) (a : Line m k → ℂ) (ha : ∀ l, a l ≠ 0)
    (hw : ∀ e, ‖gauge a z e‖ = 1) (hd : Disc ρ K (gauge a z)) :
    ∃ b, (∀ l, b l ≠ 0) ∧ Disc (4*ρ) K (gauge b z) ∧
      ∑ e, squareCost (gauge b z) e ≤ 64 * ∑ e, squareCost z e := by
  obtain ⟨F,hF,hnear,_⟩ := hd
  obtain ⟨e,hr,hc,he⟩ := clean_pivot hm hk hu F (by omega)
  refine ⟨pivotGauge z e,fun l ↦ norm_ne_zero_iff.mp ?_,⟨F,hF,?_,?_⟩,?_⟩
  · cases l <;> simp [pivotGauge,hu]
  · intro d h
    rw [← pivot_cancel hu a ha,pivot_diff hw]
    exact (cross_le hw e d).trans (by
      linarith only [hnear e (hr e.1),hnear d h,hnear _ (hr d.1),hnear _ (hc d.2)])
  · intro d _
    simp [gauge_apply,pivotGauge,hu]
  · simpa only [squareCost,pivot_diff hu,pivotCost,cross] using he

theorem raw_cutoff (hm : 0 < m) (hg : 10^16 ≤ growth m) :
    4*cutoff m ≤ m ∧ 4*radius m + 6*cutoff m/(m:ℝ) ≤ 1/100000 := by
  have hp : 0 < growth m := by linarith
  have ht : 1 ≤ growth m := by linarith
  have hn : (cutoff m:ℝ) ≤ 2 * growth m ^ 19 := by
    rw [cutoff,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ growth m ^ 19),one_le_pow₀ ht (n := 19)]
  have hu : (cutoff m:ℝ) / m ≤ 2 / growth m := by
    rw [← growth_pow m]
    field_simp
    linarith
  have hr : radius m ≤ 1 / growth m :=
    one_div_le_one_div_of_le hp (le_self_pow₀ ht (by decide : 9 ≠ 0))
  have hb : 2 / growth m ≤ 1 / 10^10 := by field_simp; linarith
  constructor
  · have he : (cutoff m:ℝ) ≤ 1/4 * m :=
      (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mp (by linarith)
    exact_mod_cast (show (4:ℝ)*cutoff m ≤ m by linarith)
  · rw [mul_div_assoc]
    linarith [show 1/growth m ≤ 2/growth m by gcongr; norm_num]

theorem ratio_charge (hm : 2 ≤ m) (hg : 10^16 ≤ growth m) (hh : h < m) (hk : k < m)
    (hu : ∀ e, ‖z e‖ = 1) (hz : z ∈ region m k) (f : Placement m h) :
    ‖ratio f z‖ ≤ exp (2816000000 * ∑ e, squareCost z e + 84000000*m) := by
  obtain ⟨a,ha,hw,hd⟩ := hz
  obtain ⟨hs,ht⟩ := raw_cutoff (by omega) hg
  obtain ⟨b,hb,hg,he⟩ := raw_gauge (by omega) hk hu hs a ha hw hd
  rw [← (ratio_invariant hh hk f).gauge_eq b hb]
  apply (sparse_bound hm hh hk (by unfold radius growth; positivity) ht hg f).trans
  rw [exp_le_exp]
  linarith only [he,Nat.cast_le (α := ℝ) |>.mpr (show cutoff m ≤ m by omega)]

end
end
end Sudoku.Rect
