module

public import Sudoku.SymmetricGradient
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating coordinate logarithmic derivatives in order of displacement -/

namespace Sudoku.Rect
@[expose] public section
open Finset Metric Real
noncomputable section
variable {m : ℕ} {F : (Fin m → ℂ) → ℂ} {C R L : ℝ}

structure GradientBound (F : (Fin m → ℂ) → ℂ) (C R : ℝ) : Prop where
  nonneg : 0 ≤ C
  diff : ∀ v ∈ ball (1 : Fin m → ℂ) R, DifferentiableAt ℂ F v
  nz : ∀ v ∈ ball (1 : Fin m → ℂ) R, F v ≠ 0
  bound : ∀ v ∈ ball (1 : Fin m → ℂ) R, ∀ j, ‖logSlope F j v‖ ≤ C * ‖v-1‖

theorem GradientBound.step (h : GradientBound F C R) {u v : Fin m → ℂ}
    (hl : 0 ≤ L) (hr : L < R) (hu : ∀ i, ‖u i-1‖ ≤ L) (hv : ∀ i, ‖v i-1‖ ≤ L)
    (j : Fin m) (hj : ∀ i, i ≠ j → u i = v i) :
    ‖F v‖ ≤ ‖F u‖ * exp (C*L*‖v j-u j‖) ∧
    ‖F v - F u‖ ≤ C*L*‖v j-u j‖ * (‖F u‖ * exp (C*L*‖v j-u j‖)) := by
  let d := v j - u j
  let Z := fun t : ℂ ↦ u + (t*d) • axis j
  let G := fun t : ℝ ↦ F (Z t)
  let D := fun t : ℝ ↦ d * fderiv ℂ F (Z t) (axis j)
  let B := C*L*‖d‖
  have hb : 0 ≤ B := mul_nonneg (mul_nonneg h.nonneg hl) (norm_nonneg _)
  have he (t : ℂ) (i) : Z t i = u i + t * (v i-u i) := by
    by_cases hi : i = j
    · simp [Z,d,axis,hi]
    · simp [Z,axis,hi,hj i hi]
  have h₀ : G 0 = F u := by simp [G,Z]
  have h₁ : G 1 = F v := by
    rw [show G 1 = F (Z 1) by simp [G],show Z 1 = v by funext i; simp [he]]
  have hx (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖Z t - 1‖ ≤ L := by
    apply (pi_norm_le_iff_of_nonneg hl).mpr
    intro i
    rw [Pi.sub_apply,Pi.one_apply,he,show u i + (t:ℂ)*(v i-u i)-1 =
      (t:ℂ)*(v i-1)+((1-t:ℝ):ℂ)*(u i-1) by simp; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [mul_le_mul_of_nonneg_left (hv i) ht.1,
      mul_le_mul_of_nonneg_left (hu i) (sub_nonneg.mpr ht.2)]
  have hz (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : Z t ∈ ball 1 R :=
    mem_ball.mpr (by rw [dist_eq_norm_sub]; exact (hx t ht).trans_lt hr)
  have hd (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt G (D t) t := by
    have hs := (((hasDerivAt_id' (t:ℂ)).mul_const d).smul_const (axis j)).const_add u
    have hf := (h.diff _ (hz t ht)).hasFDerivAt.comp_hasDerivAt (t:ℂ) hs
    rw [one_mul,map_smul,smul_eq_mul] at hf
    exact hf.comp_ofReal
  have hp (t) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖D t‖ ≤ B * ‖G t‖ + 0 := by
    have hi := Set.Ico_subset_Icc_self ht
    have hs := (h.bound _ (hz t hi) j).trans (mul_le_mul_of_nonneg_left (hx t hi) h.nonneg)
    rw [logSlope,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.nz _ (hz t hi)))] at hs
    unfold D G B
    rw [norm_mul,add_zero,mul_comm _ ‖d‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  have hg (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖G t‖ ≤ ‖F u‖ * exp B := by
    have hh := norm_le_gronwallBound_of_norm_deriv_right_le (f := G) (f' := D)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) le_rfl hp t ht
    rw [gronwallBound_ε0,sub_zero,h₀] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_of_le_one_right hb ht.2)) (norm_nonneg _))
  rw [← h₁]
  refine ⟨hg 1 (Set.right_mem_Icc.mpr zero_le_one),?_⟩
  have hu' := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht ↦ (hd t ht).hasDerivWithinAt)
    (fun t ht ↦ (hp t ht).trans (by
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (hg t (Set.Ico_subset_Icc_self ht)) hb))
  rwa [h₀] at hu'

theorem GradientBound.quadratic (h : GradientBound F C R) {v : Fin m → ℂ}
    (hv : ∀ i, ‖v i-1‖ < R) :
    ‖F v‖ ≤ ‖F 1‖ * exp (C * ∑ i, ‖v i-1‖^2) := by
  let Z := fun (S : Finset (Fin m)) i ↦ if i ∈ S then v i else 1
  suffices ∀ S, ‖F (Z S)‖ ≤ ‖F 1‖ * exp (C * ∑ i ∈ S, ‖v i-1‖^2) by
    simpa [Z] using this univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [Z,Pi.one_def]
    obtain ⟨j,hj,hm⟩ := exists_max_image S (fun i ↦ ‖v i-1‖) hs
    have hx (T : Finset (Fin m)) (ht : T ⊆ S) (i) : ‖Z T i-1‖ ≤ ‖v j-1‖ := by
      by_cases hi : i ∈ T
      · simpa [Z,hi] using hm i (ht hi)
      · simp [Z,hi]
    apply (h.step (norm_nonneg _) (hv j) (hx _ (erase_subset j S)) (hx S (Subset.refl _))
      j (fun i hi ↦ by simp [Z,hi])).1.trans
    apply (mul_le_mul_of_nonneg_right (ih _ (erase_ssubset hj)) (exp_pos _).le).trans_eq
    rw [mul_assoc,← exp_add,← sum_erase_add _ _ hj]
    simp only [Z,ite_eq_left hj,notMem_erase,ite_false,mul_add,sq,mul_assoc]

end
end
end Sudoku.Rect
