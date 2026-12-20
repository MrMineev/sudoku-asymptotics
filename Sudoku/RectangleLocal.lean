module

public import Sudoku.RectangleRaw
public import Sudoku.StableAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Relative variation of the comparison ratio along short weighted segments -/

namespace Sudoku.Rect
@[expose] public section
open Finset Real Metric
open scoped Classical
noncomputable section
variable {m k h : ℕ} {z w : Array m k} {f : Placement m h}

theorem ratio_holomorphic {S : Set ℂ} {Z : ℂ → Array m k}
    (hd : ∀ e, DifferentiableOn ℂ (fun a ↦ Z a e) S)
    (hn : ∀ a ∈ S, psi h (Z a) ≠ 0) : DifferentiableOn ℂ (fun a ↦ ratio f (Z a)) S := by
  have he (d : Index m k → ℕ) : DifferentiableOn ℂ (fun a ↦ monomial (Z a) d) S :=
    DifferentiableOn.fun_finsetProd fun e _ ↦ (hd e).pow _
  apply DifferentiableOn.div _ _ hn
  · apply DifferentiableOn.div_const
    exact DifferentiableOn.fun_sum fun _ _ ↦ he _
  apply DifferentiableOn.const_mul
  exact DifferentiableOn.fun_sum fun _ _ ↦ (he _).const_mul _

theorem near_nonzero (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hz : ∀ e, ‖z e - 1‖ ≤ 1/100000) (f : Placement m h) :
    generating f z ≠ 0 ∧ psi h z ≠ 0 := by
  have hd : Disc (1/100000) 0 z := ⟨∅,by simp [cost],fun e _ ↦ hz e,by simp⟩
  exact hd.nonzero hm hh hk (by norm_num) (by norm_num) f

theorem short_segment (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hz : ∀ e, ‖z e - 1‖ ≤ 1/100000) (hw : ∀ e, ‖w e - 1‖ ≤ 1/100000)
    (hd : weighted (w-z) ≤ 1/1000) (f : Placement m h) :
    ‖ratio f w‖ ≤ 3 * ‖ratio f z‖ := by
  have ht (t) (h : t ∈ Set.Icc (0:ℝ) 1) : Disc (1/100000) 0 (segment z w t) :=
    ⟨∅,by simp [cost],fun e _ ↦ segment_le h e 1 (hz e) (hw e),by simp⟩
  apply (segment_bound hm hh hk (by norm_num) (by norm_num) (by norm_num) ht hz hw f).trans
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans (exp_le_exp.mpr ?_) exp_one_lt_three.le
  norm_num
  linarith

theorem ratio_close (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hz : ∀ e, ‖z e - 1‖ ≤ 1/10^8) (hw : ∀ e, ‖w e - 1‖ ≤ 1/10^8)
    (hd : weighted (w-z) ≤ 1/10^5) (f : Placement m h) :
    ‖ratio f w - ratio f z‖ ≤ ‖ratio f z‖/8 := by
  let Z := fun (a : ℂ) e ↦ z e + a * (w e - z e)
  let F := fun a ↦ ratio f (Z a)
  have h₀ : F 0 = ratio f z := by simp [F,Z]
  have h₁ : F 1 = ratio f w := by simp [F,Z]
  have hn (a) (ha : a ∈ ball (0:ℂ) 64) (e) : ‖Z a e - 1‖ ≤ 1/100000 := by
    rw [mem_ball,dist_zero_right] at ha
    have he := norm_sub_le_norm_sub_add_norm_sub (w e) 1 (z e)
    rw [norm_sub_rev 1] at he
    dsimp only [Z]
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    linarith only [hz e,hw e,he,mul_le_mul_of_nonneg_right ha.le (norm_nonneg (w e-z e))]
  have hf : DifferentiableOn ℂ F (ball 0 64) :=
    ratio_holomorphic (fun e ↦ (differentiableOn_id.mul_const (w e-z e)).const_add (z e))
      (fun a ha ↦ (near_nonzero hm hh hk (hn a ha) f).2)
  have hb : Set.MapsTo F (ball 0 64) (closedBall (F 0) (4 * ‖ratio f z‖)) := by
    intro a ha
    rw [mem_closedBall,dist_eq_norm_sub,h₀]
    have he : weighted (Z a-z) ≤ 1/1000 := by
      have hx : weighted (Z a-z) = ‖a‖ * weighted (w-z) := by
        rw [weighted,weighted,mul_sum]
        apply sum_congr rfl
        intro e _
        simp only [Pi.sub_apply,Z,add_sub_cancel_left,norm_mul]
        ring
      rw [hx]
      rw [mem_ball,dist_zero_right] at ha
      exact (mul_le_mul ha.le hd (by unfold weighted; positivity) (by norm_num)).trans
        (by norm_num)
    have hu : ‖F a‖ ≤ 3*‖ratio f z‖ :=
      short_segment hm hh hk (fun e ↦ by linarith [hz e]) (hn a ha) he f
    exact (norm_sub_le _ _).trans (by linarith)
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hb
    (by simp [mem_ball] : (1:ℂ) ∈ ball 0 64)
  rw [dist_zero_right,norm_one,h₀,h₁,dist_eq_norm_sub] at he
  linarith [norm_nonneg (ratio f z)]

end
end
end Sudoku.Rect
