module

public import Sudoku.ExceptionalSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuing the logarithm when exceptional entries move simultaneously -/

namespace Sudoku
@[expose] public section
open Finset Set MeasureTheory
noncomputable section
variable {m n : ℕ} {δ : ℝ} {z w : Cell m → ℂ}

private theorem per_cont {A : ℝ → Square ℂ n} (h : ∀ i j, Continuous fun s ↦ A s i j) :
    Continuous fun s ↦ (A s).permanent :=
  continuous_finsetSum _ fun σ _ ↦ continuous_finsetProd _ fun j _ ↦ h (σ j) j

private theorem response_cont {A : ℝ → Square ℂ n} (h : ∀ i j, Continuous fun s ↦ A s i j)
    (V : Square ℂ n) {t : ℝ} (hp : (A t).permanent ≠ 0) :
    ContinuousAt (fun s ↦ response (A s) V) t := by
  apply ContinuousAt.div _ (per_cont h).continuousAt hp
  apply Continuous.continuousAt
  apply continuous_finsetSum
  intro j _
  apply per_cont
  intro i k
  by_cases he : k = j
  · simp only [he, Matrix.updateCol_self]; exact continuous_const
  · simp only [Matrix.updateCol_ne he]; exact h i k

def logChange (f : ℝ → Cell m → ℂ) (v : Cell m → ℂ) (t : ℝ) :=
  ∫ s in (0 : ℝ)..t, ratioResponse (f s) v

theorem logChange_deriv {f : ℝ → Cell m → ℂ} (v : Cell m → ℂ)
    (hf : ∀ e, Continuous fun s ↦ f s e) (hn : ∀ s ∈ Icc (0 : ℝ) 1, PoleFree (f s))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (logChange f v) (ratioResponse (f t) v) t := by
  have ha : ∀ i j, Continuous fun s ↦ permMatrix (f s) i j := fun i j ↦ hf (j,i)
  have hb : ∀ i j, Continuous fun s ↦ blockSquare (f s) i j :=
    fun i j ↦ hf ((slotEquiv m j).1, (slotEquiv m i).1)
  have ho : IsOpen {s | PoleFree (f s)} :=
    (isOpen_ne_fun (per_cont ha) continuous_const).inter
      (isOpen_ne_fun (per_cont hb) continuous_const)
  have hc (x) (hx : PoleFree (f x)) : ContinuousAt (fun s ↦ ratioResponse (f s) v) x :=
    (continuousAt_const.mul (response_cont ha _ hx.1)).sub (response_cont hb _ hx.2)
  have hi : ContinuousOn (fun s ↦ ratioResponse (f s) v) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact fun x hx ↦ (hc x (hn x ⟨hx.1, hx.2.trans ht.2⟩)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter ho hc t (hn t ht)) (hc t (hn t ht))

theorem ratio_eq_exp {f : ℝ → Cell m → ℂ} {v : Cell m → ℂ}
    (hv : ∀ s e, HasDerivAt (fun x ↦ f x e) (v e) s)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, PoleFree (f s)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    comparisonRatio (f t) = comparisonRatio (f 0) * Complex.exp (logChange f v t) := by
  have hc (e) : Continuous fun s ↦ f s e := continuous_iff_continuousAt.mpr
    (fun s ↦ (hv s e).continuousAt)
  let g (s : ℝ) := comparisonRatio (f s) * Complex.exp (-logChange f v s)
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt g 0 s := by
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    obtain ⟨ha,hb⟩ := hn s hs'
    apply ((ratio_deriv (hv s) ha hb).fun_mul (logChange_deriv v hc hn hs').neg.cexp).congr_deriv
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ ↦ 0) hd
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at he
  simp only [g, logChange, intervalIntegral.integral_same, Complex.exp_zero, div_one,
    Complex.exp_neg, ← div_eq_mul_inv] at he
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp he

def interpolate (z w : Cell m → ℂ) (t : ℝ) (e : Cell m) :=
  (t : ℂ) * (w e - z e) + z e

theorem interpolate_deriv (z w : Cell m → ℂ) (s : ℝ) (e : Cell m) :
    HasDerivAt (fun x ↦ interpolate z w x e) ((w - z) e) s := by
  simpa [interpolate] using (((hasDerivAt_id' s).ofReal_comp.mul_const (w e - z e)).add_const (z e))

theorem exceptional_log (hm : 0 < m) (hd : 0 ≤ δ) (F : Finset (Cell m))
    (hs : δ + 3 * F.card / (m : ℝ) ≤ 1 / 45056)
    (hnear : ∀ e ∉ F, ‖z e - 1‖ ≤ δ) (heq : ∀ e ∉ F, w e = z e)
    (hz : ∀ e ∈ F, ‖z e‖ ≤ 1) (hw : ∀ e ∈ F, ‖w e‖ ≤ 1) :
    (∀ t ∈ Icc (0 : ℝ) 1, PoleFree (interpolate z w t) ∧
      comparisonRatio (interpolate z w t) = comparisonRatio z *
        Complex.exp (logChange (interpolate z w) (w - z) t)) ∧
    ‖logChange (interpolate z w) (w - z) 1‖ ≤ 4718592 * F.card := by
  have hdif : ∑ e, ‖(w - z) e‖ ≤ 2 * (F.card : ℝ) := by
    rw [← sum_subset (subset_univ F) (fun e _ he ↦ by simp [heq e he])]
    apply (sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun e he ↦ ?_).trans (by simp [mul_comm])
    exact (norm_sub_le _ _).trans (by linarith [hw e he, hz e he])
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      PoleFree (interpolate z w t) ∧
      ‖ratioResponse (interpolate z w t) (w - z)‖ ≤ 2359296 * ∑ e, ‖(w - z) e‖ := by
    refine exceptional_slope hm hd F hs ?_ ?_ (interpolate_deriv z w t)
    · intro e he
      simpa [interpolate, heq e he] using hnear e he
    intro e he
    rw [show interpolate z w t e = (t : ℂ) * w e + ((1 - t : ℝ) : ℂ) * z e by
      simp [interpolate]; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith [mul_le_mul_of_nonneg_left (hw e he) ht.1,
      mul_le_mul_of_nonneg_left (hz e he) (sub_nonneg.mpr ht.2)]
  refine ⟨fun t ht ↦ ⟨(h t ht).1, ?_⟩, ?_⟩
  · have h0 : interpolate z w 0 = z := by funext e; simp [interpolate]
    simpa only [h0] using ratio_eq_exp (interpolate_deriv z w) (fun s hs ↦ (h s hs).1) ht
  unfold logChange
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4718592 * (F.card : ℝ))
    ?_).trans (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  exact (h t ⟨ht.1.le, ht.2⟩).2.trans (by linarith)

theorem exceptional_ratio (hm : 0 < m) (hd : 0 ≤ δ) (F : Finset (Cell m))
    (hs : δ + 3 * F.card / (m : ℝ) ≤ 1 / 45056)
    (hnear : ∀ e ∉ F, ‖z e - 1‖ ≤ δ) (heq : ∀ e ∉ F, w e = z e)
    (hz : ∀ e ∈ F, ‖z e‖ ≤ 1) (hw : ∀ e ∈ F, ‖w e‖ ≤ 1) :
    ‖comparisonRatio w‖ ≤ ‖comparisonRatio z‖ * Real.exp (4718592 * F.card) := by
  obtain ⟨he, hb⟩ := exceptional_log hm hd F hs hnear heq hz hw
  have ht := (he 1 (right_mem_Icc.mpr zero_le_one)).2
  rw [show interpolate z w 1 = w by funext e; simp [interpolate]] at ht
  rw [ht, norm_mul, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((Complex.re_le_norm _).trans hb)) (norm_nonneg _)

end
end
end Sudoku
