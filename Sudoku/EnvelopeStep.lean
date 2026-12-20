module

public import Sudoku.PartialAverage
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport of relative errors under complex product averages

The envelopes are exponentials of analytic functions on the enlarged
polydisc. Only the one-cell increment of the exponent must be small.
The accumulated error depends on the defect of the proposed envelopes,
not on the product of the total variations of the cell laws.
-/

namespace Sudoku.AnalyticWeights
@[expose] public section
open Finset Metric Function
open scoped Classical
noncomputable section
variable {ι J : Type} [Fintype ι] [Fintype J] {x p : ι → ℂ} {c : ℂ} {r : ℝ}

theorem LocalLaw.transport (h : LocalLaw x p c r) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball c (64*r))) (hg : DifferentiableOn ℂ g (ball c (64*r)))
    (hv : ∀ i, p i ≠ 0 → ‖g (x i) - g c‖ ≤ 1/16) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ w ∈ ball c (64*r), ‖f w‖ ≤ A * ‖Complex.exp (g w)‖) :
    ‖∑ i, p i * f (x i)‖ ≤ A * ‖∑ i, p i * Complex.exp (g (x i))‖ := by
  let F := fun w ↦ f w / Complex.exp (g w)
  have hd : DifferentiableOn ℂ F (ball c (64*r)) :=
    hf.div hg.cexp (fun _ _ ↦ Complex.exp_ne_zero _)
  have he := (h.exp_tilt hv).bound hd ha (fun w hw ↦ by
    rw [show F w = f w / Complex.exp (g w) from rfl,norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _))]
    exact hb w hw)
  have hp (i) : p i * Complex.exp (g (x i) - g c) * F (x i) =
      p i * f (x i) / Complex.exp (g c) := by
    unfold F
    rw [Complex.exp_sub]
    field_simp
  simp_rw [hp,Complex.exp_sub,← mul_div_assoc,← sum_div,norm_div] at he
  apply (div_le_div_iff_of_pos_right (norm_pos_iff.mpr (Complex.exp_ne_zero (g c)))).mp
  rw [mul_div_assoc, mul_comm A]
  exact he

variable {f : (J → ℂ) → ℂ} {G : Finset J → (J → ℂ) → ℂ} {ε : ℝ}

structure Scheme (x p : ι → ℂ) (c : ℂ) (r ε : ℝ)
    (G : Finset J → (J → ℂ) → ℂ) : Prop where
  nonneg : 0 ≤ ε
  analytic : ∀ S, regular c r (G S)
  small : ∀ S j, j ∉ S → ∀ z, inside c r z → ∀ i, p i ≠ 0 →
    ‖G S (update z j (x i)) - G S (update z j c)‖ ≤ 1/16
  defect : ∀ S j, j ∉ S → ∀ z, inside c r z →
    ‖(∑ i, p i * Complex.exp (G S (update z j (x i)))) - Complex.exp (G (insert j S) z)‖ ≤
      ε * ‖Complex.exp (G (insert j S) z)‖

theorem Scheme.propagate (s : Scheme x p c r ε G) (h : LocalLaw x p c r)
    (hf : regular c r f) {a : ℂ} {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ z, inside c r z →
      ‖f z - a * Complex.exp (G ∅ z)‖ ≤ A * ‖Complex.exp (G ∅ z)‖)
    (S : Finset J) (z : J → ℂ) (hz : inside c r z) :
    ‖partialAvg x p S f z - a * Complex.exp (G S z)‖ ≤
      ((A + ‖a‖) * (1+ε)^S.card - ‖a‖) * ‖Complex.exp (G S z)‖ := by
  induction S using Finset.induction_on generalizing z with
  | empty => simpa only [h.partial_empty,card_empty,pow_zero,mul_one,add_sub_cancel_right]
               using hb z hz
  | @insert j S hj ih =>
    let b := (A + ‖a‖) * (1+ε)^S.card - ‖a‖
    have hb' : 0 ≤ b := sub_nonneg.mpr ((le_add_of_nonneg_left ha).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [s.nonneg]))))
    let g := fun w ↦ G S (update z j w)
    let F := fun w ↦ partialAvg x p S f (update z j w) - a * Complex.exp (g w)
    have hg : DifferentiableOn ℂ g (ball c (64*r)) := s.analytic S z hz j
    have hd : DifferentiableOn ℂ F (ball c (64*r)) :=
      (h.partial_regular hf S z hz j).sub (hg.cexp.const_mul _)
    have ht := h.transport hd hg (s.small S j hj z hz) hb' (fun w hw ↦
      ih _ (hz.update_mem hw))
    let u := ∑ i, p i * Complex.exp (g (x i))
    let v := Complex.exp (G (insert j S) z)
    have he : ‖u - v‖ ≤ ε * ‖v‖ := s.defect S j hj z hz
    have hu : ‖u‖ ≤ (1+ε) * ‖v‖ := by linarith [norm_le_norm_sub_add u v]
    have hv : ‖partialAvg x p (insert j S) f z - a * u‖ ≤ b * ‖u‖ := by
      rw [h.partial_insert hj]
      unfold u
      rw [mul_sum, ← sum_sub_distrib]
      apply le_trans _ ht
      apply le_of_eq
      congr 1
      apply sum_congr rfl
      intro i _
      unfold F
      ring
    rw [card_insert_of_notMem hj,pow_succ]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (a * u) _).trans
    rw [← mul_sub, norm_mul]
    apply (add_le_add (hv.trans (mul_le_mul_of_nonneg_left hu hb'))
      (mul_le_mul_of_nonneg_left he (norm_nonneg a))).trans_eq
    unfold b v
    ring

theorem Scheme.majorize (s : Scheme x p c r ε G) (h : LocalLaw x p c r)
    (hf : regular c r f) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ z, inside c r z → ‖f z‖ ≤ A * ‖Complex.exp (G ∅ z)‖)
    (S : Finset J) (z : J → ℂ) (hz : inside c r z) :
    ‖partialAvg x p S f z‖ ≤ A * (1+ε)^S.card * ‖Complex.exp (G S z)‖ := by
  simpa using s.propagate h hf (a := 0) ha (by simpa using hb) S z hz

theorem Scheme.approximate (s : Scheme x p c r ε G) (h : LocalLaw x p c r)
    (S : Finset J) (z : J → ℂ) (hz : inside c r z) :
    ‖partialAvg x p S (fun w ↦ Complex.exp (G ∅ w)) z - Complex.exp (G S z)‖ ≤
      ((1+ε)^S.card - 1) * ‖Complex.exp (G S z)‖ := by
  simpa using s.propagate h (f := fun w ↦ Complex.exp (G ∅ w))
    (fun w hw j ↦ (s.analytic ∅ w hw j).cexp) (a := 1) (le_refl 0) (by simp) S z hz

end
end
end Sudoku.AnalyticWeights
