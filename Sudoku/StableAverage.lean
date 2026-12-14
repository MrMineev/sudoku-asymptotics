module

public import Sudoku.PartialAverage
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Relative oscillation does not grow under complex averaging

For two neighbouring inputs divide the difference by the second value.
The resulting holomorphic function is averaged against the tilted law.
Schwarz contraction for that law keeps the same bound after elimination.
-/

namespace Sudoku.AnalyticWeights
@[expose] public section
open Finset Function Metric
open scoped Classical
noncomputable section
variable {ι J : Type} [Fintype ι] [Fintype J] {x p : ι → ℂ} {c : ℂ} {r : ℝ}
  {f : (J → ℂ) → ℂ} {S : Finset J} {j : J} {z : J → ℂ}

def adjacent (j : J) (z y : J → ℂ) := ∀ k, k ≠ j → z k = y k

structure Stable (c : ℂ) (r : ℝ) (f : (J → ℂ) → ℂ) : Prop where
  analytic : regular c r f
  nz : ∀ z, inside c r z → f z ≠ 0
  close : ∀ j z y, inside c r z → inside c r y → adjacent j z y →
    ‖f z - f y‖ ≤ ‖f y‖ / 8

private theorem LocalLaw.weighted (h : LocalLaw x p c r) {g : ℂ → ℂ}
    (hn : g c ≠ 0) (hc : ∀ i, p i ≠ 0 → ‖g (x i) - g c‖ ≤ ‖g c‖ / 8) :
    Controlled x (fun i ↦ p i * g (x i)) c r := by
  have ht := h.tilt (v := fun i ↦ g (x i) / g c) (fun i hi ↦ by
    rw [div_sub_one hn,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith [hc i hi])
  refine ⟨h.pos,fun i hi ↦ h.support i (left_ne_zero_of_mul hi),?_⟩
  have hv := ht.variation
  simp only [← mul_div_assoc,norm_div,← sum_div] at hv
  exact (div_le_div_iff_of_pos_right (norm_pos_iff.mpr hn)).mp hv

private theorem LocalLaw.close_avg (h : LocalLaw x p c r) {g : ℂ → ℂ}
    (hg : ∀ i, p i ≠ 0 → ‖g (x i) - g c‖ ≤ ‖g c‖ / 8) :
    ‖(∑ i, p i * g (x i)) - g c‖ ≤ ‖g c‖ / 2 := by
  have he (i) : ‖p i * (g (x i) - g c)‖ ≤ ‖p i‖ * (‖g c‖ / 8) := by
    by_cases hi : p i = 0
    · simp [hi]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg i hi) (norm_nonneg _)
  have ht := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun i _ ↦ he i)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.mass,one_mul] at ht
  linarith [mul_le_mul_of_nonneg_right h.variation (norm_nonneg (g c))]

omit [Fintype J] in
private theorem Stable.line (s : Stable c r f) (h : LocalLaw x p c r) (j : J)
    (hz : inside c r z) (i : ι) (hi : p i ≠ 0) :
    ‖f (update z j (x i)) - f (update z j c)‖ ≤ ‖f (update z j c)‖ / 8 :=
  s.close j _ _ (hz.update_mem (h.mem hi))
    (hz.update_mem (mem_ball_self (by linarith [h.pos]))) (fun k hk ↦ by simp [hk])

theorem LocalLaw.stable_partial (h : LocalLaw x p c r) (s : Stable c r f) (S : Finset J) :
    Stable c r (partialAvg x p S f) := by
  induction S using Finset.induction_on with
  | empty => simpa only [show partialAvg x p ∅ f = f from funext (h.partial_empty f)] using s
  | @insert j S hj ih =>
    let F := partialAvg x p S f
    have hc : c ∈ ball c (64*r) := mem_ball_self (by linarith [h.pos])
    refine ⟨h.partial_regular s.analytic _,?_,?_⟩
    · intro z hz
      rw [h.partial_insert hj]
      have he := h.close_avg (g := fun a ↦ F (update z j a)) (ih.line h j hz)
      intro heq
      rw [heq,zero_sub,norm_neg] at he
      linarith [norm_pos_iff.mpr (ih.nz _ (hz.update_mem (j := j) hc))]
    intro k z y hz hy ha
    rw [h.partial_insert hj,h.partial_insert hj]
    let g := fun a ↦ F (update y j a)
    let d := fun a ↦ F (update z j a) - g a
    have hn (a) (ha : a ∈ ball c (64*r)) : g a ≠ 0 := ih.nz _ (hy.update_mem ha)
    have ht := h.weighted (g := g) (hn c hc) (ih.line h j hy)
    have hd : DifferentiableOn ℂ (fun a ↦ d a / g a) (ball c (64*r)) :=
      ((ih.analytic z hz j).sub (ih.analytic y hy j)).div (ih.analytic y hy j) hn
    have hb := ht.bound hd (by norm_num : (0:ℝ) ≤ 1/8) (fun a hw ↦ by
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn a hw)),one_div,inv_mul_eq_div]
      apply ih.close k _ _ (hz.update_mem hw) (hy.update_mem hw)
      intro l hl
      by_cases he : l = j
      · simp [he]
      simp only [update_of_ne he,ha l hl])
    have he (i) : p i * g (x i) * (d (x i) / g (x i)) =
        p i * F (update z j (x i)) - p i * F (update y j (x i)) := by
      by_cases hi : p i = 0
      · simp [hi]
      rw [mul_assoc,mul_div_cancel₀ _ (hn _ (h.mem hi))]
      exact mul_sub _ _ _
    simp only [he,sum_sub_distrib,one_div,← div_eq_mul_inv] at hb
    exact hb

theorem LocalLaw.stable_ratio (h : LocalLaw x p c r) (s : Stable c r f)
    (hj : j ∉ S) (hz : inside c r z) {w : ℂ} (hw : w ∈ ball c (64*r)) :
    ‖partialAvg x p S f (update z j w) / partialAvg x p (insert j S) f z‖ ≤ 3 := by
  have hs := h.stable_partial s S
  let g := fun a ↦ partialAvg x p S f (update z j a)
  have he := h.close_avg (g := g) (hs.line h j hz)
  have ha : ‖g w - g c‖ ≤ ‖g c‖ / 8 :=
    hs.close j _ _ (hz.update_mem hw) (hz.update_mem (mem_ball_self (by linarith [h.pos])))
      (fun k hk ↦ by simp [hk])
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr ((h.stable_partial s _).nz z hz)),
    h.partial_insert hj]
  change ‖g w‖ ≤ 3 * ‖∑ i, p i * g (x i)‖
  rw [norm_sub_rev] at he
  linarith [norm_nonneg (g c),norm_le_norm_sub_add (g w) (g c),
    norm_le_norm_sub_add (g c) (∑ i, p i * g (x i))]

def Oscillation (c : ℂ) (r d : ℝ) (f : (J → ℂ) → ℂ) :=
  ∀ j z y, inside c r z → inside c r y → adjacent j z y → ‖f z - f y‖ ≤ d

omit [Fintype J] in
theorem Oscillation.stable {d : ℝ} (ho : Oscillation c r d f) (hf : regular c r f)
    {a : ℂ} (ha : ‖a‖ * d ≤ 1/16) :
    Stable c r (fun z ↦ Complex.exp (a * f z)) := by
  refine ⟨fun z hz j ↦ ((hf z hz j).const_mul a).cexp,
    fun _ _ ↦ Complex.exp_ne_zero _,?_⟩
  intro j z y hz hy hj
  have he : ‖a * f z - a * f y‖ ≤ 1/16 := by
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul_of_nonneg_left (ho j z y hz hy hj) (norm_nonneg _)).trans ha
  have hb := (Complex.norm_exp_sub_one_le (by linarith : ‖a * f z - a * f y‖ ≤ 1)).trans
    (by linarith : 2 * ‖a * f z - a * f y‖ ≤ 1/8)
  rw [Complex.exp_sub,div_sub_one (Complex.exp_ne_zero _),norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _)),one_div,inv_mul_eq_div] at hb
  exact hb

end
end
end Sudoku.AnalyticWeights
