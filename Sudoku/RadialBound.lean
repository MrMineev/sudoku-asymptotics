module

public import Sudoku.CumulantReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform control of the three cumulants under radial dilation -/

namespace Sudoku
@[expose] public section
open Finset Function Metric AnalyticWeights
open scoped Classical
noncomputable section

namespace AnalyticWeights
variable {ι J : Type} [Fintype ι] [Fintype J] {x p : ι → ℂ}
  {f : (J → ℂ) → ℂ} {r t : ℝ}

theorem LocalLaw.envelope_bound (h : LocalLaw x p 1 r) (hi : Increments x p 1 r t f)
    (ht : t ≤ 1/3) (hf : f 1 = 0) (S : Finset J) : ‖envelope x p f S 1‖ ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [h.envelope_empty,hf]
  | @insert j S hj ih =>
    have hc : (1:ℂ) ∈ ball 1 (64*r) := mem_ball_self (by linarith [h.pos])
    have he : ‖envelope x p f S 1 - envelope x p f (insert j S) 1‖ ≤ 3*t := by
      have ha := (hi S j hj 1 (fun _ ↦ hc) 1 hc).total (by linarith)
      rw [show update (1 : J → ℂ) j 1 = 1 by exact update_eq_self _ _] at ha
      simp only [envelope,cumulants]
      rw [add_sub_add_comm,add_sub_add_comm (moment _ _ _ _ _ 1)]
      exact ha
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    rw [norm_sub_rev] at he
    exact (norm_le_norm_sub_add _ (envelope x p f S 1)).trans (by linarith)

def dilate (x : ι → ℂ) (a : ℂ) (i : ι) := 1 + a * (x i - 1)

theorem LocalLaw.dilate {s : ℝ} (h : LocalLaw x p 1 r) (hs : 0 < s)
    {a : ℂ} (ha : ‖a‖ * r ≤ s) : LocalLaw (AnalyticWeights.dilate x a) p 1 s := by
  refine ⟨hs,?_,h.mass,h.variation⟩
  intro i hi
  rw [AnalyticWeights.dilate,dist_eq_norm_sub,add_sub_cancel_left,norm_mul,← dist_eq_norm_sub]
  exact (mul_le_mul_of_nonneg_left (h.support _ hi) (norm_nonneg _)).trans ha

end AnalyticWeights

namespace Mesh
variable {m : ℕ}

def root (m : ℕ) := Complex.exp (2 * Real.pi * Complex.I / ((m^4 : ℕ) : ℂ))
def points (m : ℕ) := meshPoint (q := m^4) (root m)
def weights (m : ℕ) := nearLaw (q := m^4) (root m) m

def radialWith (m : ℕ) (p : Fin (m^4) → ℂ) (a : ℂ) :=
  AnalyticWeights.envelope (dilate (points m) a) p (logRatio (m := m)) univ 1

def radial (m : ℕ) := radialWith m (weights m)

theorem radial_one (m : ℕ) : radial m 1 = logPeak m := by
  have h : dilate (points m) 1 = points m := by funext i; simp [dilate]
  rw [radial,radialWith,h]
  rfl

theorem radialWith_bound {p : Fin (m^4) → ℂ} {r : ℝ} (hm : 0 < m) (h : LocalLaw (points m) p 1 r)
    {a : ℂ} (ha : ‖a‖ * r ≤ 1/10^7) : ‖radialWith m p a‖ ≤ (m:ℝ)^2 := by
  have h' := h.dilate (by norm_num : (0:ℝ) < 1/10^7) ha
  have hi := h'.increments (logRatio_regular hm (by norm_num) le_rfl)
    (by norm_num) (logRatio_oscillation hm (by norm_num) le_rfl)
  simpa only [card_univ,show Fintype.card (Cell m) = m^2 by simp [Cell,sq],Nat.cast_pow,radialWith]
    using h'.envelope_bound hi (by norm_num) logRatio_one univ

theorem radial_bound (hm : 0 < m) (h : LocalLaw (points m) (weights m) 1 (radius m))
    {a : ℂ} (ha : ‖a‖ * radius m ≤ 1/10^7) : ‖radial m a‖ ≤ (m:ℝ)^2 :=
  radialWith_bound hm h ha

end Mesh
end
end
end Sudoku
