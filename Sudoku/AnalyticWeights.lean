module

public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation for a complex weighted sum

A normalized complex measure need not contract the supremum norm. For
holomorphic functions it does if its support is close to the centre of
the disc relative to the total variation. This property survives tilts.
-/

namespace Sudoku.AnalyticWeights
@[expose] public section
open Finset Metric
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [Fintype ι] {x p : ι → ℂ} {c : ℂ} {r : ℝ} {f : ℂ → ℂ}

private theorem disk_map {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖z - a‖ < ‖1 - conj a * z‖ := by
  have h : ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  have hp := mul_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha (by decide : 2 ≠ 0)))
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide : 2 ≠ 0)))
  nlinarith [norm_nonneg (1 - conj a * z)]

theorem schwarz_gap (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball c (64*r)))
    (hb : ∀ z ∈ ball c (64*r), ‖f z‖ < 1) {z : ℂ} (hz : dist z c ≤ r) :
    ‖f z - f c‖ ≤ (1 - ‖f c‖) / 16 := by
  let g := fun w ↦ (f w - f c) / (1 - conj (f c) * f w)
  have hc := hb c (mem_ball_self (by positivity))
  have hp (w) (hw : w ∈ ball c (64*r)) : 0 < ‖1 - conj (f c) * f w‖ :=
    (norm_nonneg _).trans_lt (disk_map hc (hb w hw))
  have hg : DifferentiableOn ℂ g (ball c (64*r)) :=
    (hd.sub_const _).div ((hd.const_mul _).const_sub _)
      (fun w hw ↦ norm_pos_iff.mp (hp w hw))
  have h0 : g c = 0 := by simp [g]
  have hm : Set.MapsTo g (ball c (64*r)) (closedBall (g c) 1) := by
    intro w hw
    rw [mem_closedBall, h0, dist_zero_right]
    unfold g
    rw [norm_div,
      div_le_iff₀ (hp w hw), one_mul]
    exact (disk_map hc (hb w hw)).le
  have hw : z ∈ ball c (64*r) := mem_ball.mpr (by linarith)
  have he := (Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hm hw).trans
    (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [h0, dist_zero_right, show 1 / (64*r) * r = 1/64 by field_simp] at he
  unfold g at he
  rw [norm_div, div_le_iff₀ (hp z hw)] at he
  have h₁ : 1 - conj (f c) * f z =
      ((1 - ‖f c‖^2 : ℝ) : ℂ) - conj (f c) * (f z - f c) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self]
    ring
  have h₂ := norm_sub_le (((1 - ‖f c‖^2 : ℝ) : ℂ)) (conj (f c) * (f z - f c))
  rw [← h₁, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hc.le)), norm_mul,
    Complex.norm_conj] at h₂
  linarith only [he,h₂, mul_le_mul_of_nonneg_right hc.le (norm_nonneg (f z - f c)),
    sq_nonneg (1 - ‖f c‖), hc]

structure Controlled (x p : ι → ℂ) (c : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  support : ∀ i, p i ≠ 0 → dist (x i) c ≤ r
  variation : ∑ i, ‖p i‖ ≤ 16 * ‖∑ i, p i‖

theorem Controlled.bound (h : Controlled x p c r) (hd : DifferentiableOn ℂ f (ball c (64*r)))
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ z ∈ ball c (64*r), ‖f z‖ ≤ A) :
    ‖∑ i, p i * f (x i)‖ ≤ ‖∑ i, p i‖ * A := by
  have ht (i) : ‖p i * (f (x i) - f c)‖ ≤ ‖p i‖ * ((A - ‖f c‖) / 16) := by
    by_cases hi : p i = 0
    · simp [hi]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    suffices 16 * ‖f (x i) - f c‖ + ‖f c‖ ≤ A by linarith
    apply le_of_forall_gt_imp_ge_of_dense
    intro B hB
    have hp := ha.trans_lt hB
    have he := schwarz_gap h.pos (hd.div_const (B : ℂ)) (fun z hz ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
        div_lt_iff₀ hp, one_mul]
      exact (hb z hz).trans_lt hB) (h.support i hi)
    rw [← sub_div, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at he
    field_simp at he
    linarith
  have hc := hb c (mem_ball_self (by linarith [h.pos]))
  have he := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun i _ ↦ ht i)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at he
  apply (norm_le_norm_sub_add _ ((∑ i, p i) * f c)).trans
  rw [norm_mul]
  linarith only [he, mul_le_mul_of_nonneg_right h.variation (sub_nonneg.mpr hc)]

structure LocalLaw (x p : ι → ℂ) (c : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  support : ∀ i, p i ≠ 0 → dist (x i) c ≤ r
  mass : ∑ i, p i = 1
  variation : ∑ i, ‖p i‖ ≤ 4

theorem LocalLaw.tilt (h : LocalLaw x p c r) {v : ι → ℂ}
    (hv : ∀ i, p i ≠ 0 → ‖v i - 1‖ ≤ 1/8) :
    Controlled x (fun i ↦ p i * v i) c r := by
  refine ⟨h.pos, fun i hi ↦ h.support i (left_ne_zero_of_mul hi), ?_⟩
  have he (i) : ‖p i * v i - p i‖ ≤ ‖p i‖ * (1/8) := by
    rw [← mul_sub_one, norm_mul]
    by_cases hi : p i = 0
    · simp [hi]
    exact mul_le_mul_of_nonneg_left (hv i hi) (norm_nonneg _)
  have hs := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun i _ ↦ he i)
  rw [sum_sub_distrib, h.mass, ← sum_mul, norm_sub_rev] at hs
  have hu := norm_le_norm_sub_add (1 : ℂ) (∑ i, p i * v i)
  rw [norm_one] at hu
  have ht := sum_le_sum (s := univ) fun i _ ↦
    (norm_le_norm_sub_add (p i * v i) (p i)).trans (add_le_add (he i) le_rfl)
  rw [sum_add_distrib, ← sum_mul] at ht
  linarith only [ht,hs,hu,h.variation]

theorem LocalLaw.exp_tilt (h : LocalLaw x p c r) {v : ι → ℂ}
    (hv : ∀ i, p i ≠ 0 → ‖v i‖ ≤ 1/16) :
    Controlled x (fun i ↦ p i * Complex.exp (v i)) c r := by
  apply h.tilt
  intro i hi
  have ht := hv i hi
  exact (Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)

end
end
end Sudoku.AnalyticWeights
