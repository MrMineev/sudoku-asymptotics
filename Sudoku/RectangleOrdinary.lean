module

public import Sudoku.RectangleLocal
public import Sudoku.NearLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging ordinary entries at a fixed dummy row -/

namespace Sudoku.Rect
@[expose] public section
open Finset Metric Function AnalyticWeights
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {ζ a : ℂ} {v u : Fin m → ℂ} {r : ℝ}

abbrev Ordinary (m k : ℕ) := Fin k × Fin m

def slice (a : ℂ) (v : Fin m → ℂ) (z : Ordinary m k → ℂ) (e : Index m k) :=
  match e.1 with
  | none => v e.2
  | some i => 1 + a * (z (i,e.2) - 1)

def ordinary (f : Placement m h) (a : ℂ) (v : Fin m → ℂ) (z : Ordinary m k → ℂ) :=
  ratio f (slice a v z)

def Small (v : Fin m → ℂ) := ∀ j, ‖v j - 1‖ ≤ 1/10^8

theorem slice_near (ha : ‖a‖*(64*r) ≤ 1/10^8) (hv : Small v)
    {z : Ordinary m k → ℂ} (hz : inside 1 r z) (e : Index m k) :
    ‖slice a v z e - 1‖ ≤ 1/10^8 := by
  rcases e with ⟨_|i,j⟩
  · exact hv j
  · simp only [slice,add_sub_cancel_left,norm_mul]
    apply le_trans _ ha
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [dist_eq_norm_sub] using (mem_ball.mp (hz (i,j))).le

theorem slice_change (a : ℂ) (v : Fin m → ℂ)
    {z y : Ordinary m k → ℂ} {j : Ordinary m k} (hj : adjacent j z y) :
    weighted (slice a v z - slice a v y) =
      ‖slice a v z (some j.1,j.2) - slice a v y (some j.1,j.2)‖ := by
  rw [weighted,sum_eq_single (some j.1,j.2)]
  · simp [copies]
  · rintro ⟨_|i,c⟩ _ hi
    · simp [slice]
    · have he : (i,c) ≠ j := fun h ↦ hi (by rw [← h])
      simp [slice,hj _ he]
  · simp

theorem ordinary_stable (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (ha : ‖a‖*(64*r) ≤ 1/10^8) (hv : Small v) (f : Placement m h) :
    AnalyticWeights.Stable 1 r (ordinary (k := k) f a v) := by
  have hn (z : Ordinary m k → ℂ) (hz : inside 1 r z) :=
    near_nonzero hm hh hk (z := slice a v z) (fun e ↦ by linarith [slice_near ha hv hz e]) f
  refine ⟨?_,fun z hz ↦ div_ne_zero (hn z hz).1 (hn z hz).2,?_⟩
  · intro z hz j
    let _ : DecidableEq (Ordinary m k) := fun a b ↦ Classical.propDecidable (a = b)
    apply ratio_holomorphic (Z := fun w ↦ slice a v (update z j w))
      _ (fun w hw ↦ (hn _ (hz.update_mem hw)).2)
    rintro ⟨_|i,c⟩
    · exact differentiableOn_const _
    · simp only [slice]
      by_cases he : (i,c) = j
      · simp only [he,update_self]
        exact ((differentiableOn_id.sub_const _).const_mul _).const_add _
      · simp only [update_of_ne he]
        exact differentiableOn_const _
  · intro j z y hz hy hj
    apply ratio_close hm hh hk (slice_near ha hv hy) (slice_near ha hv hz)
    rw [slice_change a v hj]
    let e : Index m k := (some j.1,j.2)
    have ht := norm_sub_le_norm_sub_add_norm_sub (slice a v z e) 1 (slice a v y e)
    rw [norm_sub_rev 1] at ht
    linarith only [ht,slice_near ha hv hy e,slice_near ha hv hz e]

def ordinaryAvg (k : ℕ) (f : Placement m h) (a : ℂ) (x p : Fin q → ℂ) (v : Fin m → ℂ) :=
  partialAvg x p univ (ordinary (k := k) f a v) 1

theorem one_inside {J : Type} (hr : 0 < r) : inside 1 r (1 : J → ℂ) :=
  fun _ ↦ mem_ball_self (by positivity)

variable {x p : Fin q → ℂ}

theorem ordinaryAvg_ne (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hp : LocalLaw x p 1 r) (ha : ‖a‖*(64*r) ≤ 1/10^8) (hv : Small v)
    (f : Placement m h) : ordinaryAvg k f a x p v ≠ 0 :=
  (hp.stable_partial (ordinary_stable hm hh hk ha hv f) univ).nz _ (one_inside hp.pos)

theorem ordinaryAvg_bound (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hp : LocalLaw x p 1 r) (ha : ‖a‖*(64*r) ≤ 1/10^8) (hv : Small v)
    (f : Placement m h) {g : (Ordinary m k → ℂ) → ℂ} (hg : regular 1 r g)
    {B : ℝ} (hb : 0 ≤ B) (hd : ∀ z, inside 1 r z → ‖g z‖ ≤ ‖ordinary f a v z‖ * B) :
    ‖partialAvg x p univ g 1‖ ≤ ‖ordinaryAvg k f a x p v‖ * B :=
  hp.dominated (ordinary_stable hm hh hk ha hv f) hg hb hd univ (one_inside hp.pos)

theorem slice_dummy (a : ℂ) (v u : Fin m → ℂ) (z : Ordinary m k → ℂ) :
    weighted (slice a v z - slice a u z) =
      ((m-k:ℕ):ℝ) * ∑ j, ‖v j - u j‖ := by
  simp [weighted,Fintype.sum_prod_type,Fintype.sum_option,slice,copies,mul_sum]

theorem dummy_change (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hp : LocalLaw x p 1 r) (ha : ‖a‖*(64*r) ≤ 1/10^8) (hv : Small v) (hu : Small u)
    (hd : ((m-k:ℕ):ℝ) * ∑ j, ‖v j - u j‖ ≤ 1/10^5) (f : Placement m h) :
    ‖ordinaryAvg k f a x p v - ordinaryAvg k f a x p u‖ ≤ ‖ordinaryAvg k f a x p u‖/8 := by
  let g := fun z : Ordinary m k → ℂ ↦ ordinary f a v z - ordinary f a u z
  have hg : regular 1 r g := fun z hz j ↦
    ((ordinary_stable hm hh hk ha hv f).analytic z hz j).sub
      ((ordinary_stable hm hh hk ha hu f).analytic z hz j)
  have he (z : Ordinary m k → ℂ) (hz : inside 1 r z) :
      ‖g z‖ ≤ ‖ordinary f a u z‖ * (1/8) := by
    rw [← div_eq_mul_one_div]
    apply ratio_close hm hh hk (slice_near ha hu hz) (slice_near ha hv hz)
    rwa [slice_dummy]
  simpa only [ordinaryAvg,partialAvg,g,mul_sub,sum_sub_distrib,← div_eq_mul_one_div] using
    ordinaryAvg_bound hm hh hk hp ha hu f hg (by norm_num : (0:ℝ) ≤ 1/8) he

end
end
end Sudoku.Rect
