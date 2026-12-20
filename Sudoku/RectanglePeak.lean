module

public import Sudoku.RectangleRadial
public import Sudoku.RectangleLogTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-stage near Poisson average for partial stacks -/

namespace Sudoku.Rect
@[expose] public section
open Metric Mesh AnalyticWeights Filter
noncomputable section
variable {m k h : ℕ} {ζ a : ℂ}

def rowMean (m k h : ℕ) := m*(m-k)-h

def peak (k : ℕ) (f : Placement m h) (ζ : ℂ) :=
  joint k f (meshPoint (q := m^6) ζ) (nearLaw ζ m)
    (trimLaw ζ (rowMean m k h) (rowRadius m k))

theorem rowMean_bounds (hh : h < m) (hk : k+1 < m) :
    m ≤ rowMean m k h ∧ rowMean m k h ≤ m^2 ∧ m*(m-k) ≤ 2*rowMean m k h := by
  let e : Index m k := (none,⟨0,by omega⟩)
  exact ⟨(mean_bounds hh hk e).1,(mean_bounds hh hk e).2,(copies_bound hh hk e).2⟩

theorem row_concentration (hh : h < m) (hk : k+1 < m) :
    growth m ^ 2 ≤ 2 * rowMean m k h * rowRadius m k ^ 2 := by
  have hn : (m:ℝ)*((m-k:ℕ):ℝ) ≤ 2 * rowMean m k h := by
    exact_mod_cast (rowMean_bounds hh hk).2.2
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
  have hm : 0 < m := by omega
  have hp : 0 < growth m := by unfold growth; positivity
  rw [mul_assoc,rowRadius_sq (by omega),← growth_pow m,radius]
  exact le_of_eq (by field_simp)

theorem peak_laws (hz : IsPrimitiveRoot ζ (m^6)) (hm : 1000 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : Real.log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) :
    LocalLaw (meshPoint (q := m^6) ζ) (nearLaw ζ m) 1 (radius m) ∧
    LocalLaw (meshPoint (q := m^6) ζ) (trimLaw ζ (rowMean m k h) (rowRadius m k)) 1
      (rowRadius m k) := by
  have hm' : 1 < m := by omega
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨hn,hu,_⟩ := rowMean_bounds hh hk
  refine ⟨near_law hz hm (Nat.pow_lt_pow_right hm' (by decide : 2 < 6)) hg hl,
    trim_law hz hm hn hu ?_ hg hl (rowRadius_pos (by omega)) (row_concentration hh hk)⟩
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hu 2)
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right hm' (by decide)

theorem peak_admissible (hg : 10^16 ≤ growth m) (hk : k < m)
    (ha : a ∈ closedBall (0:ℂ) (logRadius m)) :
    RadialDisc m k (radius m) (rowRadius m k) a := by
  have hp : 0 < growth m := by linarith
  have ht : ‖a‖ * (64*radius m) ≤ 64/10^13 := by
    rw [mem_closedBall,dist_zero_right] at ha
    apply (mul_le_mul_of_nonneg_right ha (by unfold radius; positivity)).trans
    unfold logRadius radius
    exact le_of_eq (by field_simp)
  refine ⟨by linarith,?_,?_⟩
  · have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rowRadius_le hk)
      (by norm_num : (0:ℝ) ≤ 64)) (norm_nonneg a)
    linarith
  rw [show 2*10^18*((m-k:ℕ):ℝ)*(‖a‖*(64*rowRadius m k))^2 =
      2*10^18*(‖a‖*64)^2*(((m-k:ℕ):ℝ)*rowRadius m k^2) by ring,rowRadius_sq hk,
    mul_assoc (2*10^18),← mul_pow,mul_assoc]
  have hb := pow_le_pow_left₀ (by unfold radius; positivity) ht 2
  linarith

theorem peak_tail (hz : IsPrimitiveRoot ζ (m^6)) (hm : 1000 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : Real.log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) (f : Placement m h) :
    ∃ E : ℂ, ‖E‖ ≤ logError m ∧ peak k f ζ 1 = Complex.exp (logSix (peak k f ζ) + E) := by
  obtain ⟨hp,hd⟩ := peak_laws hz hm hg hl hh hk
  obtain ⟨L,h₀,hL⟩ := joint_log (by omega) hh (by omega : k < m) hp hd
    (fun _ ha ↦ peak_admissible hg (by omega) ha) f
  exact log_tail hg h₀ hL

end
end
end Sudoku.Rect
