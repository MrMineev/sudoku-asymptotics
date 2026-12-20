module

public import Sudoku.RectangleSplitLaw
public import Sudoku.FrozenGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Freezing selected phases of a partial stack -/

namespace Sudoku.Rect
@[expose] public section
open Finset Mesh AnalyticWeights Real
open scoped Classical
noncomputable section
variable {m k h : ℕ} {S : Finset (Index m k)} {w z : Array m k}

def big (S : Finset (Index m k)) (w : Array m k) :=
  S.filter fun e ↦ radius m ≤ ‖w e-1‖

def rowSet (S : Finset (Index m k)) := univ.filter fun j ↦ (none,j) ∈ S

def refRow (S : Finset (Index m k)) (w : Array m k) (v : Fin m → ℂ) (j : Fin m) :=
  if (none,j) ∈ S then
    if radius m ≤ ‖w (none,j)-1‖ then 1 else w (none,j)
  else v j

theorem sparse_change (hm : 2 ≤ m) (hh : h < m) (hk : k < m) {K : ℕ}
    (hs : 64*radius m + 6*K/(m:ℝ) ≤ 1/100000) (hdw : Disc (64*radius m) K w)
    (hz : ∀ e, ‖z e-1‖ ≤ 64*radius m) (hw : ∀ e ∈ S, ‖w e‖ = 1)
    (he : ∀ e ∉ S, w e = z e) (f : Placement m h) :
    ‖ratio f w‖ ≤ ‖ratio f z‖ * exp (100000000*cost S) := by
  have hr : 0 ≤ 64*radius m := by unfold radius growth; positivity
  have hu : 64*radius m ≤ 1/100000 := by
    linarith [show 0 ≤ 6*(K:ℝ)/m by positivity]
  have hb (e) : ‖z e‖ ≤ 2 := by
    have ht := norm_le_norm_sub_add (z e) 1
    rw [norm_one] at ht
    linarith [hz e]
  have ht (e) : ‖w e-1‖ ≤ 3 := by
    by_cases h : e ∈ S
    · exact (norm_sub_le _ _).trans (by rw [hw e h,norm_one]; norm_num)
    rw [he e h]; linarith [hz e]
  have hd (t) (h : t ∈ Set.Icc (0:ℝ) 1) : Disc (64*radius m) K (segment z w t) := by
    obtain ⟨U,hU,hn,hx⟩ := hdw
    refine ⟨U,hU,fun e h' ↦ segment_le h e 1 (hz e) (hn e h'),?_⟩
    intro e he'
    simpa only [sub_zero] using segment_le (z := z) (w := w) (L := 2) h e 0
      (by simpa using hb e) (by simpa using hx e he')
  have hx : weighted (w-z) ≤ 3*cost S := by
    rw [weighted,← sum_subset (subset_univ S) (fun e _ h ↦ by simp [he e h]),
      cost,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro e h
    rw [Pi.sub_apply,mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (by rw [hw e h]; linarith [hb e])) (Nat.cast_nonneg _)
  apply (segment_bound hm hh hk hr hs (by norm_num : (0:ℝ) ≤ 3) hd
    (fun e ↦ by linarith [hz e]) ht f).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [exp_le_exp]
  apply (mul_le_mul (by linarith : 4000000*(2*3+9*(64*radius m+6*K/(m:ℝ))) ≤ 30000000)
    hx (by unfold weighted; positivity) (by norm_num)).trans
  linarith [Nat.cast_nonneg (α := ℝ) (cost S)]

theorem freeze_disc (hw : ∀ e, ‖w e‖ = 1) (S : Finset (Index m k))
    (hz : ∀ e, ‖z e-1‖ ≤ 64*radius m) :
    Disc (64*radius m) (cost (big S w)) (patch S w z) := by
  refine ⟨big S w,le_rfl,?_,?_⟩
  · intro e he
    by_cases hi : e ∈ S
    · rw [patch,ite_eq_left hi]
      have ht : ‖w e-1‖ < radius m := lt_of_not_ge fun h ↦ he (mem_filter.mpr ⟨hi,h⟩)
      linarith [norm_nonneg (w e-1)]
    simpa [patch,hi] using hz e
  intro e he
  simp [patch,(mem_filter.mp he).1,hw]

theorem enlarged_small (hg : 10^16 ≤ growth m) {K : ℕ} (hk : K < cutoff m) :
    64*radius m + 6*K/(m:ℝ) ≤ 1/100000 := by
  have hp : 0 < growth m := by linarith
  have hK : (K:ℝ) ≤ growth m ^ 19 :=
    (Nat.cast_le.mpr (show K ≤ ⌊growth m ^ 19⌋₊ by unfold cutoff at hk; omega)).trans
      (Nat.floor_le (by positivity))
  have ht : (K:ℝ)/m ≤ 1/growth m := by rw [← growth_pow m]; field_simp; linarith
  have hr : radius m ≤ 1/growth m := one_div_le_one_div_of_le hp
    (le_self_pow₀ (by linarith) (by decide : 9 ≠ 0))
  rw [mul_div_assoc]
  linarith [one_div_le_one_div_of_le (by norm_num) hg]

theorem refRow_le {v : Fin m → ℂ} (hv : ∀ i, ‖v i-1‖ ≤ 64*radius m)
    (S : Finset (Index m k)) (w : Array m k) (j : Fin m) :
    ‖refRow S w v j-1‖ ≤ 64*radius m := by
  unfold refRow
  split
  · split
    · simp; unfold radius growth; positivity
    next ht => linarith [lt_of_not_ge ht,norm_nonneg (w (none,j)-1)]
  exact hv j

theorem patch_compare (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (hg : 10^16 ≤ growth m)
    (hw : ∀ e, ‖w e‖ = 1) (hs : cost (big S w) < cutoff m)
    {v : Fin m → ℂ} (hv : ∀ i, ‖v i-1‖ ≤ 64*radius m)
    {y : Ordinary m k → ℂ} (hy : inside 1 (radius m) y) (f : Placement m h) :
    ‖ratio f (patch S w (combine v y))‖ ≤ ‖ordinary f 1 (refRow S w v) y‖ *
      exp (100000000*(cost (big S w) + (S.card:ℝ))) := by
  let T := S.filter fun e ↦ e.1 ≠ none ∨ radius m ≤ ‖w e-1‖
  have hT : cost T ≤ cost (big S w) + S.card := by
    unfold cost T big
    rw [sum_filter,sum_filter,show S.card = ∑ _ ∈ S, (1:ℕ) by simp,← sum_add_distrib]
    apply sum_le_sum
    rintro ⟨_|i,j⟩ _
    · simp
    simp [copies]
  have h₁ : ∀ i, ‖y i-1‖ ≤ 64*radius m :=
    fun i ↦ by simpa [dist_eq_norm_sub] using (Metric.mem_ball.mp (hy i)).le
  have hz (e : Index m k) : ‖slice 1 (refRow S w v) y e-1‖ ≤ 64*radius m := by
    rcases e with ⟨_|i,j⟩
    · exact refRow_le hv S w j
    simpa [slice] using h₁ (i,j)
  have hb (e) (he : e ∈ T) : ‖patch S w (combine v y) e‖ = 1 := by
    simp [patch,(mem_filter.mp he).1,hw]
  have he (e) (ht : e ∉ T) : patch S w (combine v y) e = slice 1 (refRow S w v) y e := by
    rcases e with ⟨_|i,j⟩
    · simp only [T,mem_filter,ne_eq,not_true_eq_false,false_or] at ht
      by_cases hi : (none,j) ∈ S
      · simp [refRow,patch,slice,hi,show ¬radius m ≤ ‖w (none,j)-1‖ from fun h ↦ ht ⟨hi,h⟩]
      simp [refRow,patch,slice,hi,combine]
    simp [T] at ht
    simp [patch,ht,slice,combine]
  have hd := freeze_disc hw S (z := combine v y) (by
    rintro ⟨_|i,j⟩
    · exact hv j
    exact h₁ (i,j))
  apply (sparse_change hm hh hk (enlarged_small hg hs) hd hz hb he f).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hT) (by norm_num)

end
end
end Sudoku.Rect
