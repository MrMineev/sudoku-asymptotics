module

public import Sudoku.RectangleSlope
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A weighted quadratic estimate without a Hessian

Turn on the cells in order of increasing deviation. At each step the
sup-norm factor in the slope bound is exactly the size of the increment.
Charge the exceptional set separately in a single simultaneous step.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m k h K : ℕ} {ρ L : ℝ} {z w : Array m k}

def segment (z w : Array m k) (t : ℝ) : Array m k :=
  fun e ↦ (t:ℂ) * (w e - z e) + z e

theorem segment_le {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (e : Index m k) (c : ℂ)
    (hz : ‖z e - c‖ ≤ L) (hw : ‖w e - c‖ ≤ L) : ‖segment z w t e - c‖ ≤ L := by
  rw [show segment z w t e - c = (t:ℂ)*(w e - c) + ((1-t:ℝ):ℂ)*(z e - c) by
    simp [segment]; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith [mul_le_mul_of_nonneg_left hw ht.1,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht.2)]

theorem segment_bound (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (hr : 0 ≤ ρ)
    (hs : ρ + 6*K/m ≤ 1/100000) (hl : 0 ≤ L)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 1, Disc ρ K (segment z w t))
    (hz : ∀ e, ‖z e - 1‖ ≤ L) (hw : ∀ e, ‖w e - 1‖ ≤ L) (f : Placement m h) :
    ‖ratio f w‖ ≤ ‖ratio f z‖ * exp (4000000 * (2*L + 9*(ρ + 6*K/m)) * weighted (w-z)) := by
  obtain ⟨b,_⟩ := generating_permanents hk f z
  let g (t) := ratio f (segment z w t)
  let p (t) := drift b hh hk (segment z w t) (w-z)
  let C := 4000000 * (2*L + 9*(ρ + 6*K/m)) * weighted (w-z)
  have hv (t : ℝ) (e) : HasDerivAt (fun x ↦ segment z w x e) ((w-z) e) t := by
    simpa [segment] using (((hasDerivAt_id' t).ofReal_comp.mul_const (w e - z e)).add_const (z e))
  have hg (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt g (g t*p t) t :=
    drift_deriv hh hk b (hv t) ((hd t ht).nonzero hm hh hk hr (by linarith) f)
  have hp (t) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖g t*p t‖ ≤ C * ‖g t‖ + 0 := by
    have ht' := Set.Ico_subset_Icc_self ht
    rw [norm_mul,mul_comm,add_zero]
    exact mul_le_mul_of_nonneg_right (slope hm hh hk hr hs (hd t ht') hl
      (fun e ↦ segment_le ht' e 1 (hz e) (hw e)) (hv t) b) (norm_nonneg _)
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := fun t ↦ g t*p t)
    (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) le_rfl hp 1
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [gronwallBound_ε0,sub_zero,mul_one,g,show segment z w 1 = w by
    funext e; simp [segment],show segment z w 0 = z by funext e; simp [segment]] using he

theorem ratio_unit (hh : h < m) (hk : k < m) (f : Placement m h) :
    ratio f (1 : Array m k) = 1 := by
  obtain ⟨b,hb⟩ := generating_permanents hk f (1 : Array m k)
  rw [ratio,hb,psi_one hh hk,div_one]
  exact prod_eq_one fun s _ ↦ by
    simp [expanded,Matrix.permanent,Fintype.card_perm,div_self (factorial_ne _)]

def squareCost (z : Array m k) (e : Index m k) := (copies m e.1:ℝ) * ‖z e - 1‖^2

theorem quadratic (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hz : ∀ e, ‖z e - 1‖ ≤ 1/100000) (f : Placement m h) :
    ‖ratio f z‖ ≤ exp (44000000 * ∑ e, squareCost z e) := by
  let x (S : Finset (Index m k)) : Array m k := fun e ↦ if e ∈ S then z e else 1
  suffices ∀ S, ‖ratio f (x S)‖ ≤ exp (44000000 * ∑ e ∈ S, squareCost z e) by
    simpa [x] using this univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [show x ∅ = 1 by ext; simp [x],ratio_unit hh hk]; simp
    obtain ⟨e,he,ha⟩ := exists_max_image S (fun i ↦ ‖z i-1‖) hS
    let T := S.erase e
    let d := ‖z e-1‖
    have hd : 0 ≤ d := norm_nonneg _
    have hx (U : Finset (Index m k)) (hu : U ⊆ S) (i) : ‖x U i - 1‖ ≤ d := by
      by_cases hi : i ∈ U
      · simpa only [x,ite_eq_left hi] using ha i (hu hi)
      · simpa [x,hi] using hd
    have ht := hx T (erase_subset _ _)
    have hs := hx S (Subset.refl _)
    have hb (t) (h : t ∈ Set.Icc (0:ℝ) 1) : Disc d 0 (segment (x T) (x S) t) :=
      ⟨∅,by simp [cost],fun i _ ↦ segment_le h i 1 (ht i) (hs i),by simp⟩
    have hw : weighted (x S - x T) = (copies m e.1:ℝ)*d := by
      rw [weighted,sum_eq_single e]
      · simp [x,T,he,d]
      · intro i _ hi; simp [x,T,hi]
      · simp
    have hu := segment_bound hm hh hk hd (by simpa using hz e) hd hb ht hs f
    rw [hw] at hu
    apply hu.trans
    apply (mul_le_mul_of_nonneg_right (ih T (erase_ssubset he)) (exp_pos _).le).trans_eq
    rw [← exp_add,← sum_erase_add _ _ he]
    congr 1
    simp only [T,d,squareCost,Nat.cast_zero, mul_zero,zero_div]
    ring

theorem sparse_bound (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (hr : 0 ≤ ρ)
    (hs : ρ + 6*K/m ≤ 1/100000) (hz : Disc ρ K z) (f : Placement m h) :
    ‖ratio f z‖ ≤ exp (44000000 * ∑ e, squareCost z e + 84000000*K) := by
  obtain ⟨F,hF,hn,hb⟩ := hz
  let y : Array m k := fun e ↦ if e ∈ F then 1 else z e
  have hρ : ρ ≤ 1/100000 := by linarith [show 0 ≤ 6*(K:ℝ)/m by positivity]
  have hy (e) : ‖y e - 1‖ ≤ ρ := by
    by_cases he : e ∈ F
    · simpa [y,he] using hr
    · simpa [y,he] using hn e he
  have hl (e) : ‖z e - 1‖ ≤ 3 := by
    by_cases he : e ∈ F
    · exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hb e he])
    · linarith [hn e he]
  have hd (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : Disc ρ K (segment y z t) := by
    refine ⟨F,hF,fun e he ↦ segment_le ht e 1 (hy e) (hn e he),fun e he ↦ ?_⟩
    simpa only [sub_zero] using segment_le (z := y) (w := z) (L := 2) ht e 0
      (by simp [y,he]) (by simpa using hb e he)
  have hw : weighted (z-y) ≤ 3*K := by
    rw [weighted,← sum_subset (subset_univ F) (fun e _ he ↦ by simp [y,he])]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hF)
      (by norm_num : (0:ℝ) ≤ 3))
    rw [cost,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro e he
    simp only [Pi.sub_apply,y,ite_eq_left he]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hl e) (Nat.cast_nonneg _)
  apply (segment_bound hm hh hk hr hs (by norm_num : (0:ℝ) ≤ 3) hd
    (fun e ↦ by linarith [hy e]) hl f).trans
  apply (mul_le_mul_of_nonneg_right (quadratic hm hh hk (fun e ↦ (hy e).trans hρ) f)
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro e _
    by_cases he : e ∈ F
    · simp [squareCost,y,he]; positivity
    · simp [squareCost,y,he]
  · exact (mul_le_mul (by linarith : 4000000*(2*3+9*(ρ+6*K/m)) ≤ 28000000)
      hw (by unfold weighted; positivity) (by norm_num)).trans_eq (by ring)

end
end
end Sudoku.Rect
