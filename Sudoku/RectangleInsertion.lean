module

public import Sudoku.RectangleFreeze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Relative cost of an arbitrary set of fixed mesh entries

Keep the fixed entries throughout both contractions. The raw cutoff
is imposed on their large deviations only, not on the enlarged discs.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset Mesh AnalyticWeights Real Metric Function
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {S : Finset (Index m k)} {w : Array m k}
  {x p d : Fin q → ℂ}

def siteRadius (e : Index m k) :=
  match e.1 with
  | none => rowRadius m k
  | some _ => radius m

def siteEnergy (e : Index m k) (a : ℂ) :=
  (4*10^18:ℝ)*copies m e.1 * max (64*siteRadius e) ‖a-1‖ ^ 2

def insertion (e : Index m k) (a : ℂ) :=
  exp (siteEnergy e a + 100000000 *
    ((if radius m ≤ ‖a-1‖ then (copies m e.1:ℝ) else 0) + 1))

theorem insertion_prod (S : Finset (Index m k)) (w : Array m k) :
    (∏ e ∈ S, insertion e (w e)) =
      exp (∑ e ∈ S, siteEnergy e (w e)) *
        exp (100000000*(cost (big S w) + (S.card:ℝ))) := by
  unfold insertion
  rw [← exp_sum,sum_add_distrib,← mul_sum,sum_add_distrib,← sum_filter,exp_add]
  simp [cost,big]

private theorem freeze_energy (S : Finset (Index m k)) (w : Array m k) (v : Fin m → ℂ) :
    2*(2*10^18*((m-k:ℕ):ℝ)) *
      (∑ j ∈ rowSet S, max (64*rowRadius m k) ‖refRow S w v j-1‖ ^ 2) ≤
      ∑ e ∈ S, siteEnergy e (w e) := by
  let g := fun j : Fin m ↦ ((none,j) : Index m k)
  have hs : (rowSet S).image g ⊆ S := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hj).2
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f := fun e ↦ siteEnergy e (w e))
    (fun _ _ _ ↦ by unfold siteEnergy; positivity))
  rw [sum_image (by intro i _ j _ he; exact congrArg Prod.snd he),mul_sum]
  apply sum_le_sum
  intro j hj
  have he : ‖refRow S w v j-1‖ ≤ ‖w (none,j)-1‖ := by
    simp only [refRow,ite_eq_left (mem_filter.mp hj).2]
    split <;> simp
  simp only [siteEnergy,g,siteRadius,copies,show (2:ℝ)*(2*10^18*((m-k:ℕ):ℝ)) =
    4*10^18*((m-k:ℕ):ℝ) by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _))
    (max_le_max le_rfl he) _) (by positivity)

theorem row_inside {v : Fin m → ℂ} (hk : k < m) (hv : inside 1 (rowRadius m k) v)
    (i : Fin m) : ‖v i-1‖ ≤ 64*radius m := by
  have ht := (mem_ball.mp (hv i)).le
  rw [dist_eq_norm_sub] at ht
  linarith [rowRadius_le hk]

private theorem patch_diff (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (hg : 10^16 ≤ growth m)
    (hw : ∀ e, ‖w e‖ = 1) (hs : cost (big S w) < cutoff m)
    (f : Placement m h) {U : Set ℂ} {Z : ℂ → Array m k}
    (hd : ∀ e, DifferentiableOn ℂ (fun a ↦ Z a e) U)
    (hz : ∀ a ∈ U, ∀ e, ‖Z a e-1‖ ≤ 64*radius m) :
    DifferentiableOn ℂ (fun a ↦ ratio f (patch S w (Z a))) U := by
  apply ratio_holomorphic (Z := fun a ↦ patch S w (Z a))
  · intro e
    by_cases he : e ∈ S
    · simp only [patch,ite_eq_left he]; exact differentiableOn_const _
    simpa only [patch,ite_eq_right he] using hd e
  intro a ha
  exact ((freeze_disc hw S (hz a ha)).nonzero hm hh hk (by unfold radius growth; positivity)
    ((enlarged_small hg hs).trans (by norm_num)) f).2

def frozen (f : Placement m h) (S : Finset (Index m k)) (w : Array m k)
    (v : Fin m → ℂ) (y : Ordinary m k → ℂ) := ratio f (patch S w (combine v y))

theorem frozen_regular (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (hg : 10^16 ≤ growth m)
    (hw : ∀ e, ‖w e‖ = 1) (hs : cost (big S w) < cutoff m) (f : Placement m h)
    {v : Fin m → ℂ} (hv : inside 1 (rowRadius m k) v) :
    regular 1 (radius m) (frozen f S w v) := by
  intro y hy j
  let _ : DecidableEq (Ordinary m k) := fun a b ↦ Classical.propDecidable (a = b)
  apply patch_diff hm hh hk hg hw hs f (Z := fun a ↦ combine v (update y j a))
  · rintro ⟨_|i,c⟩
    · exact differentiableOn_const _
    simp only [combine]
    by_cases he : (i,c) = j
    · simp only [he,update_self]; exact differentiableOn_id
    simp only [update_of_ne he]; exact differentiableOn_const _
  intro a ha
  rintro ⟨_|i,c⟩
  · exact row_inside hk hv c
  simpa only [combine,dist_eq_norm_sub] using
    (mem_ball.mp (hy.update_mem (j := j) ha (i,c))).le

theorem frozen_avg_regular (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (hg : 10^16 ≤ growth m)
    (hw : ∀ e, ‖w e‖ = 1) (hs : cost (big S w) < cutoff m) (f : Placement m h)
    (hp : LocalLaw x p 1 (radius m)) :
    regular 1 (rowRadius m k) (fun v ↦ partialAvg x p univ (frozen f S w v) 1) := by
  intro v hv j a ha
  let _ : DecidableEq (Fin m) := fun a b ↦ Classical.propDecidable (a = b)
  refine (hp.partial_diff (a := a) (f := fun b ↦ frozen f S w (update v j b))
    ?_ univ).differentiableWithinAt
  intro y hy
  refine (patch_diff hm hh hk hg hw hs f (Z := fun b ↦ combine (update v j b) y)
    ?_ ?_).differentiableAt (isOpen_ball.mem_nhds ha)
  · rintro ⟨_|i,c⟩
    · simp only [combine]
      by_cases he : c = j
      · simp only [he,update_self]; exact differentiableOn_id
      simp only [update_of_ne he]; exact differentiableOn_const _
    exact differentiableOn_const _
  intro b hb
  rintro ⟨_|i,c⟩
  · exact row_inside hk (hv.update_mem (j := j) hb) c
  simpa only [combine,dist_eq_norm_sub] using (mem_ball.mp (hy (i,c))).le

theorem frozen_bound (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (hg : 10^16 ≤ growth m)
    (hw : ∀ e, ‖w e‖ = 1) (hs : cost (big S w) < cutoff m) (f : Placement m h)
    (hp : LocalLaw x p 1 (radius m)) (hd : LocalLaw x d 1 (rowRadius m k)) :
    ‖nested k x p d (fun z ↦ ratio f (patch S w z))‖ ≤
      ‖joint k f x p d 1‖ * ∏ e ∈ S, insertion e (w e) := by
  have ha := peak_admissible hg hk (a := 1) (by simp; linarith [logRadius_large hg])
  have hr := ha.row
  rw [norm_one,one_mul] at hr
  apply hd.dominated (A := ∏ e ∈ S, insertion e (w e)) (row_stable hm hh hk hp hd.pos ha f)
    (frozen_avg_regular hm hh hk hg hw hs f hp)
    (prod_nonneg fun _ _ ↦ (exp_pos _).le) _ univ (one_inside hd.pos)
  intro v hv
  have ht : 64*radius m < 1/10^9 := by
    have hu : radius m ≤ 1/growth m := one_div_le_one_div_of_le (by linarith)
      (le_self_pow₀ (by linarith) (by decide : 9 ≠ 0))
    linarith [one_div_le_one_div_of_le (by norm_num) hg]
  have hb := refRow_le (row_inside hk hv) S w
  have hu : Small (refRow S w v) := fun i ↦ by linarith [hb i]
  apply (ordinaryAvg_bound hm hh hk hp ha.ordinary hu f (frozen_regular hm hh hk hg hw hs f hv)
    (exp_pos _).le (fun _ hy ↦ patch_compare hm hh hk hg hw hs (row_inside hk hv) hy f)).trans
  rw [insertion_prod,← mul_assoc,rowIntegrand,show expandRow 1 v = v by ext; simp [expandRow]]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have hv' (i) : ‖v i-1‖ ≤ 64*rowRadius m k := by
    simpa [dist_eq_norm_sub] using (mem_ball.mp (hv i)).le
  apply ((dummy_gradient hm hh hk hp ha.ordinary f).freeze hr hv' (rowSet S)
    (fun i _ ↦ (hb i).trans_lt ht) (by intro i hi; simp [rowSet] at hi; simp [refRow,hi])).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (freeze_energy S w v)) (norm_nonneg _)

end
end
end Sudoku.Rect
