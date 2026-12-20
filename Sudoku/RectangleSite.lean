module

public import Sudoku.RectangleInsertion
public import Sudoku.RectanglePerturbation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absorbing insertion costs into the Poisson decay -/

namespace Sudoku.Rect
@[expose] public section
open Finset Mesh AnalyticWeights Real
noncomputable section
variable {m k h : ℕ} {ζ : ℂ} {a : ℂ}

theorem site_bounds (hk : k < m) (e : Index m k) :
    0 < siteRadius e ∧ siteRadius e ≤ radius m ∧
      (copies m e.1:ℝ) * siteRadius e ^ 2 = radius m ^ 2 := by
  rcases e with ⟨_|i,c⟩
  · exact ⟨rowRadius_pos hk,rowRadius_le hk,rowRadius_sq hk⟩
  have hm : 0 < m := by omega
  simp only [siteRadius,copies,Nat.cast_one,one_mul]
  exact ⟨by unfold radius growth; positivity,le_rfl,trivial⟩

theorem site_scale (hm : 0 < m) : (m:ℝ) * radius m ^ 2 = growth m ^ 2 := by
  have ht : 0 < growth m := by unfold growth; positivity
  rw [← growth_pow m,radius]
  field_simp

theorem site_concentration (hh : h < m) (hk : k+1 < m) (e : Index m k) :
    growth m ^ 2 ≤ 2*target m k h e*siteRadius e ^ 2 := by
  have hu : (m:ℝ)*copies m e.1 ≤ 2*target m k h e := by
    exact_mod_cast (copies_bound hh hk e).2
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  rw [mul_assoc,(site_bounds (by omega) e).2.2,site_scale (by omega)]

theorem site_inner (hg : 10^16 ≤ growth m) (hk : k < m)
    (e : Index m k) (ha : ‖a-1‖ < siteRadius e) :
    insertion e a ≤ exp (growth m ^ 2 / 16) := by
  obtain ⟨hs,hr,he⟩ := site_bounds hk e
  have hu : radius m ≤ 1 := by
    simpa [radius] using one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ (show 1 ≤ growth m by linarith) (n := 9))
  rw [insertion,exp_le_exp,siteEnergy,ite_eq_right (not_le.mpr (ha.trans_le hr)),
    max_eq_left (by linarith),mul_pow,mul_mul_mul_comm,he]
  nlinarith only [sq_le_sq₀ (by linarith : (0:ℝ) ≤ 10^16)
    (by linarith : 0 ≤ growth m) |>.mpr hg,
    pow_le_pow_left₀ (hs.le.trans hr) hu 2]

theorem site_outer (hm : 10^26 ≤ m) (hg : 10^16 ≤ growth m)
    (hh : h < m) (hk : k+1 < m) (e : Index m k) (ha : siteRadius e ≤ ‖a-1‖) :
    insertion e a ≤ exp (target m k h e * ‖a-1‖^2 / 4) := by
  have hc : (m:ℝ)*copies m e.1 ≤ 2*target m k h e := by
    exact_mod_cast (copies_bound hh hk e).2
  have hg' := pow_le_pow_left₀ (by norm_num) hg 2
  have hs := (site_bounds (by omega) e).1
  have ht := (site_concentration hh hk e).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs.le ha 2) (by positivity))
  have hu : 10^26*(copies m e.1:ℝ) ≤ 2*target m k h e :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg _)).trans hc
  have he : siteEnergy e a ≤ target m k h e * ‖a-1‖^2 / 8 := by
    have hv : max (64*siteRadius e) ‖a-1‖ ≤ 64*‖a-1‖ := max_le (by linarith) (by linarith)
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _)) hv 2)
      (by positivity : (0:ℝ) ≤ 4*10^18*copies m e.1)).trans
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg ‖a-1‖),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (copies m e.1)) (sq_nonneg ‖a-1‖)]
  rw [insertion,exp_le_exp]
  split
  · next hb =>
    have hv : growth m ^ 2 * copies m e.1 ≤ 2*target m k h e*‖a-1‖^2 := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      rw [← site_scale (by omega),mul_right_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by unfold radius growth; positivity) hb 2) (by positivity)
    linarith only [he,hv,ht,hg',mul_le_mul_of_nonneg_right hg'
      (Nat.cast_nonneg (α := ℝ) (copies m e.1))]
  linarith only [he,ht,hg']

theorem site_trim (ζ : ℂ) (h q : ℕ) (e : Index m k) :
    nearProduct (q := q) ζ h e = trimLaw ζ (target m k h e) (siteRadius e) := by
  rcases e with ⟨_|i,c⟩ <;> rfl

theorem site_discrepancy (hz : IsPrimitiveRoot ζ (m^6)) (hm : 10^26 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) (e : Index m k) :
    (∑ i : Fin (m^6), ‖fullProduct ζ h e i - nearProduct ζ h e i‖ *
      insertion e (meshPoint ζ i)) ≤ perturbCost m := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨hn,hu⟩ := mean_bounds hh hk e
  have hq : target m k h e ^ 2 < m^6 := by
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hu 2)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by decide)
  simp only [site_trim,fullProduct]
  exact weighted_trim hz (by omega) hn hu hq hg hl (site_bounds (by omega) e).1
    (site_concentration hh hk e) (insertion e) (fun _ ↦ (exp_pos _).le)
    (fun _ ↦ site_inner hg (by omega) e) (fun _ ↦ site_outer hm hg hh hk e)

end
end
end Sudoku.Rect
