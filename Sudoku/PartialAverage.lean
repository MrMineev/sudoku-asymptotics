module

public import Sudoku.AnalyticWeights
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Partial product averages preserve separate holomorphy -/

namespace Sudoku.AnalyticWeights
@[expose] public section
open Finset Metric Function
open scoped Classical
noncomputable section
variable {ι J : Type} [Fintype ι] [Fintype J] {x p : ι → ℂ} {c : ℂ} {r : ℝ}
  {f : (J → ℂ) → ℂ} {S : Finset J} {j : J} {z : J → ℂ}

def inside (c : ℂ) (r : ℝ) (z : J → ℂ) := ∀ i, z i ∈ ball c (64*r)

def regular (c : ℂ) (r : ℝ) (f : (J → ℂ) → ℂ) :=
  ∀ z, inside c r z → ∀ j, DifferentiableOn ℂ (fun w ↦ f (update z j w)) (ball c (64*r))

def fixCells (x : ι → ℂ) (S : Finset J) (k : J → ι) (z : J → ℂ) (i : J) :=
  if i ∈ S then x (k i) else z i

def partialAvg (x p : ι → ℂ) (S : Finset J) (f : (J → ℂ) → ℂ) (z : J → ℂ) :=
  ∑ k : J → ι, (∏ i, p (k i)) * f (fixCells x S k z)

omit [Fintype J] in
theorem inside.update_mem (hz : inside c r z) {w : ℂ} (hw : w ∈ ball c (64*r)) :
    inside c r (update z j w) := by
  intro i
  by_cases h : i = j
  · simpa [h] using hw
  simpa [h] using hz i

theorem LocalLaw.mem (h : LocalLaw x p c r) {i : ι} (hi : p i ≠ 0) :
    x i ∈ ball c (64*r) := mem_ball.mpr ((h.support i hi).trans_lt (by linarith [h.pos]))

theorem LocalLaw.partial_empty (h : LocalLaw x p c r) (f : (J → ℂ) → ℂ) (z : J → ℂ) :
    partialAvg x p ∅ f z = f z := by
  have hm := Fintype.prod_sum (fun _ : J ↦ p)
  simp only [h.mass,prod_const_one] at hm
  have he (k : J → ι) : fixCells x ∅ k z = z := by funext i; simp [fixCells]
  simp only [partialAvg,he,← sum_mul,← hm,one_mul]

private def exchange (j : J) : ((J → ι) × ι) ≃ ((J → ι) × ι) where
  toFun t := (update t.1 j t.2, t.1 j)
  invFun t := (update t.1 j t.2, t.1 j)
  left_inv t := by simp
  right_inv t := by simp

theorem LocalLaw.partial_insert (h : LocalLaw x p c r) (hj : j ∉ S)
    (f : (J → ℂ) → ℂ) (z : J → ℂ) :
    partialAvg x p (insert j S) f z =
      ∑ a, p a * partialAvg x p S f (update z j (x a)) := by
  let g := fun t : (J → ι) × ι ↦
    p t.2 * ((∏ i, p (t.1 i)) * f (fixCells x S t.1 (update z j (x t.2))))
  have hs := (exchange j).sum_comp g
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm (f := fun k a ↦ g (k,a))] at hs
  unfold partialAvg
  simp only [mul_sum]
  change _ = ∑ a, ∑ k, g (k,a)
  rw [← hs]
  apply sum_congr rfl
  intro k _
  rw [← one_mul ((∏ i, p (k i)) * _), ← h.mass, sum_mul]
  apply sum_congr rfl
  intro a _
  have he : fixCells x S (update k j a) (update z j (x (k j))) =
      fixCells x (insert j S) k z := by
    funext i
    by_cases hi : i = j <;> simp [fixCells,hi,hj]
  have hp : (∏ i ∈ univ.erase j, p (update k j a i)) = ∏ i ∈ univ.erase j, p (k i) := by
    apply prod_congr rfl
    intro i hi
    rw [update_of_ne (mem_erase.mp hi).1]
  change _ = p (k j) * ((∏ i, p (update k j a i)) *
    f (fixCells x S (update k j a) (update z j (x (k j)))))
  rw [he,← mul_prod_erase _ (fun i ↦ p (update k j a i)) (mem_univ j),hp,
    ← mul_prod_erase _ (fun i ↦ p (k i)) (mem_univ j),update_self]
  ring

theorem LocalLaw.partial_regular (h : LocalLaw x p c r) (hf : regular c r f) (S : Finset J) :
    regular c r (partialAvg x p S f) := by
  intro z hz j
  unfold partialAvg
  apply DifferentiableOn.fun_sum
  intro k _
  by_cases hk : (∏ i, p (k i)) = 0
  · simp only [hk,zero_mul]
    exact differentiableOn_const _
  apply DifferentiableOn.const_mul
  by_cases hj : j ∈ S
  · have he (w : ℂ) : fixCells x S k (update z j w) = fixCells x S k z := by
      funext i
      by_cases hi : i = j <;> simp [fixCells, hi, hj]
    simp_rw [he]
    exact differentiableOn_const _
  have he (w : ℂ) : fixCells x S k (update z j w) = update (fixCells x S k z) j w := by
    funext i
    by_cases hi : i = j <;> simp [fixCells, hi, hj]
  simp_rw [he]
  apply hf
  intro i
  unfold fixCells
  split
  · exact h.mem fun hi ↦ hk (prod_eq_zero (mem_univ i) hi)
  exact hz i

end
end
end Sudoku.AnalyticWeights
