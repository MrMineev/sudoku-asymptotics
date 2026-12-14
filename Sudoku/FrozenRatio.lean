module

public import Sudoku.NearLaw
public import Sudoku.EnvelopeStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Freezing exceptional cells in the enlarged polydisc -/

namespace Sudoku.Mesh
@[expose] public section
open Finset AnalyticWeights Metric Function
open scoped Classical
noncomputable section
variable {m : ℕ} {r : ℝ} {F : Finset (Cell m)} {u z : Cell m → ℂ}

def freeze (F : Finset (Cell m)) (u z : Cell m → ℂ) (e : Cell m) :=
  if e ∈ F then u e else z e

def frozenRatio (F : Finset (Cell m)) (u z : Cell m → ℂ) :=
  comparisonRatio (freeze F u z)

theorem frozen_regular (hm : 0 < m) (hr : 0 < r)
    (hs : 128*r + 3*F.card / (m : ℝ) ≤ 1/45056) (hu : ∀ e, ‖u e‖ = 1) :
    regular 1 r (frozenRatio F u) := by
  intro z hz j
  let _ : DecidableEq (Cell m) := fun a b ↦ Classical.propDecidable (a = b)
  let w := fun a : ℂ ↦ freeze F u (update z j a)
  have hd (e) : DifferentiableOn ℂ (fun a ↦ w a e) (ball 1 (64*r)) := by
    by_cases he : e ∈ F
    · simp only [w,freeze,he,ite_true]
      exact differentiableOn_const _
    by_cases hj : e = j
    · subst e
      simp only [w,freeze,he,ite_false,update_self]
      exact differentiableOn_id
    simp only [w,freeze,he,ite_false,update_of_ne hj]
    exact differentiableOn_const _
  have hn (a) (ha : a ∈ ball (1 : ℂ) (64*r)) : blockAverage (w a) ≠ 0 := by
    apply (exceptions_nonzero hm (show 0 ≤ 64*r by positivity) F _ _ (by linarith)
      (z := w a)).2
    · intro e he
      simpa [w,freeze,he,dist_eq_norm_sub] using
        (mem_ball.mp ((hz.update_mem (j := j) ha) e)).le
    · intro e he
      simp [w,freeze,he,hu]; norm_num
  apply DifferentiableOn.div (c := fun a ↦ ((permMatrix (w a)).permanent / m.factorial) ^
    (m ^ 2)) _ _ hn
  · apply DifferentiableOn.pow
    apply DifferentiableOn.div_const
    apply DifferentiableOn.fun_sum
    intro σ _
    apply DifferentiableOn.fun_finsetProd
    exact fun i _ ↦ hd (i,σ i)
  apply DifferentiableOn.div_const
  apply DifferentiableOn.fun_sum
  intro σ _
  apply DifferentiableOn.fun_finsetProd
  exact fun i _ ↦ hd (i.1,(σ i).1)

theorem frozen_bound (hm : 0 < m) (hr : 0 < r)
    (hs : 128*r + 3*F.card / (m : ℝ) ≤ 1/45056)
    (hu : ∀ e, ‖u e‖ = 1) (hz : inside 1 r z) :
    ‖frozenRatio F u z‖ ≤ ‖comparisonRatio z‖ * Real.exp (4718592 * F.card) := by
  let d : ℂ := ↑(1+64*r)
  have hd : ‖d‖ = 1+64*r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hp : 0 < ‖d‖ := by rw [hd]; positivity
  have hn := norm_pos_iff.mp hp
  let a := fun _ : Fin m ↦ d⁻¹
  have he (v : Cell m → ℂ) (e) : rescale v a 1 e = v e / d := by
    simp [rescale,a,div_eq_mul_inv]
  have ht (e) : ‖z e - 1‖ ≤ 64*r := by
    simpa only [dist_eq_norm_sub] using (mem_ball.mp (hz e)).le
  have hi (v : Cell m → ℂ) : comparisonRatio (rescale v a 1) = comparisonRatio v :=
    ratio_invariant m v a 1 (fun _ ↦ inv_ne_zero hn) (fun _ ↦ one_ne_zero)
  rw [frozenRatio, ← hi (freeze F u z), ← hi z]
  apply exceptional_ratio hm (by positivity) F hs
  · intro e _
    rw [he,div_sub_one hn,norm_div,div_le_iff₀ hp,hd]
    have hd' : ‖(1 : ℂ) - d‖ = 64*r := by
      rw [norm_sub_rev,show d - 1 = ↑(64*r : ℝ) by simp [d], Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (by positivity)]
    nlinarith [norm_sub_le_norm_sub_add_norm_sub (z e) 1 d, ht e]
  · intro e he'
    simp [he,freeze,he']
  · intro e _
    rw [he,norm_div,div_le_iff₀ hp,hd]
    have hh := norm_le_norm_sub_add (z e) 1
    rw [norm_one] at hh
    linarith [ht e]
  intro e he'
  rw [he,norm_div,div_le_iff₀ hp,hd,freeze,ite_eq_left he',hu]
  linarith

theorem enlarged_cutoff (hg : 10^16 ≤ growth m) (hf : F.card < cutoff m) :
    128*radius m + 3*F.card / (m : ℝ) ≤ 1/45056 := by
  have hp : 0 < growth m := by linarith
  have hk : (F.card : ℝ) ≤ growth m ^ 19 :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hf)).trans (Nat.floor_le (by positivity))
  have ha : radius m ≤ 1 / growth m :=
    one_div_le_one_div_of_le hp (le_self_pow₀ (by linarith) (by decide : 9 ≠ 0))
  have hb : 3 * F.card / (m : ℝ) ≤ 3 * (1 / growth m) := by
    rw [← growth_pow m]
    field_simp
    linarith
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10^16) hg]

end
end
end Sudoku.Mesh
