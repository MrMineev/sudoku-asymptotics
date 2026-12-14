module

public import Sudoku.CubicExp
public import Sudoku.EnvelopeStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Third-order conditional cumulants for a complex product law

Subtract the cumulants after inserting the new cell before expanding the
exponential. The weighted Taylor polynomial then averages to exactly one.
-/

namespace Sudoku.AnalyticWeights
@[expose] public section
open Finset Function Metric
open scoped Classical
noncomputable section

def second (u v : ℂ) := (v - u^2)/2

def third (u v w : ℂ) := (w - 3*u*v + 2*u^3)/6

def cumulants (u v w : ℂ) := u + second u v + third u v w

variable {ι J : Type} [Fintype ι] [Fintype J] {x p : ι → ℂ} {c : ℂ} {r t : ℝ}
  {f : (J → ℂ) → ℂ} {S : Finset J} {j : J} {z : J → ℂ}

theorem cubic_cancel (h : LocalLaw x p c r) {u v w : ι → ℂ} {U V W : ℂ}
    (hu : ∑ i, p i * u i = U) (hv : ∑ i, p i * v i = V) (hw : ∑ i, p i * w i = W) :
    ∑ i, p i * cubic (u i - U) (second (u i) (v i) - second U V)
      (third (u i) (v i) (w i) - third U V W) = 1 := by
  have he (i : ι) : p i * cubic (u i - U) (second (u i) (v i) - second U V)
      (third (u i) (v i) (w i) - third U V W) =
      p i + (p i * u i - p i * U) * (1 - U + U^2 - V/2) +
        (p i * v i - p i * V) * ((1-U)/2) + (p i * w i - p i * W) * (1/6) := by
    unfold cubic second third
    ring
  simp only [he,sum_add_distrib,← sum_mul,sum_sub_distrib,hu,hv,hw,h.mass,one_mul,
    sub_self,zero_mul,add_zero]

theorem cubic_defect (h : LocalLaw x p c r) {u v w : ι → ℂ} {U V W : ℂ}
    (hu : ∑ i, p i * u i = U) (hv : ∑ i, p i * v i = V) (hw : ∑ i, p i * w i = W)
    (ht : t ≤ 1/3)
    (hb : ∀ i, p i ≠ 0 → Graded t (u i - U) (second (u i) (v i) - second U V)
      (third (u i) (v i) (w i) - third U V W)) :
    ‖(∑ i, p i * Complex.exp (cumulants (u i) (v i) (w i))) - Complex.exp (cumulants U V W)‖ ≤
      400*t^4 * ‖Complex.exp (cumulants U V W)‖ := by
  let d := fun i ↦ cumulants (u i) (v i) (w i) - cumulants U V W
  let B := Complex.exp (cumulants U V W)
  have he (i) : p i * Complex.exp (cumulants (u i) (v i) (w i)) =
      p i * Complex.exp (d i) * B := by
    unfold d B
    rw [mul_assoc,← Complex.exp_add,sub_add_cancel]
  simp_rw [he,← sum_mul]
  rw [← sub_one_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← cubic_cancel h hu hv hw,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, ‖p i‖ * (100*t^4) := by
      apply sum_le_sum
      intro i _
      by_cases hi : p i = 0
      · simp [hi]
      rw [← mul_sub,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      unfold d cumulants
      rw [add_sub_add_comm,add_sub_add_comm (u i)]
      exact (hb i hi).error ht
    _ ≤ 400*t^4 := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right h.variation (by positivity : 0 ≤ 100*t^4)).trans_eq
        (by ring)

def moment (x p : ι → ℂ) (f : (J → ℂ) → ℂ) (S : Finset J) (z : J → ℂ) (n : ℕ) :=
  partialAvg x p S (fun y ↦ f y ^ n) z

def envelope (x p : ι → ℂ) (f : (J → ℂ) → ℂ) (S : Finset J) (z : J → ℂ) :=
  let M := moment x p f S z
  cumulants (M 1) (M 2) (M 3)

theorem LocalLaw.envelope_empty (h : LocalLaw x p c r) (f : (J → ℂ) → ℂ) (z : J → ℂ) :
    envelope x p f ∅ z = f z := by
  simp only [envelope,moment,h.partial_empty,cumulants,second,third]
  ring

theorem LocalLaw.envelope_regular (h : LocalLaw x p c r) (hf : regular c r f) (S : Finset J) :
    regular c r (envelope x p f S) := by
  intro z hz j
  have hd (n : ℕ) : DifferentiableOn ℂ (fun w ↦ moment x p f S (update z j w) n)
      (ball c (64*r)) :=
    h.partial_regular (f := fun y ↦ f y ^ n) (fun y hy k ↦ (hf y hy k).pow n) S z hz j
  exact ((hd 1).add (((hd 2).sub ((hd 1).pow 2)).div_const _)).add
    ((((hd 3).sub (((hd 1).const_mul _).mul (hd 2))).add
      (((hd 1).pow 3).const_mul _)).div_const _)

def Increments (x p : ι → ℂ) (c : ℂ) (r t : ℝ) (f : (J → ℂ) → ℂ) :=
  ∀ (S : Finset J) j, j ∉ S → ∀ z, inside c r z → ∀ w ∈ ball c (64*r),
    let M := moment x p f S (update z j w)
    let N := moment x p f (insert j S) z
    Graded t (M 1 - N 1) (second (M 1) (M 2) - second (N 1) (N 2))
      (third (M 1) (M 2) (M 3) - third (N 1) (N 2) (N 3))

theorem LocalLaw.cubic_scheme (h : LocalLaw x p c r) (hf : regular c r f)
    (ht : t ≤ 1/100) (hi : Increments x p c r t f) :
    Scheme x p c r (400*t^4) (envelope x p f) where
  nonneg := by positivity
  analytic := h.envelope_regular hf
  small S j hj z hz i hp := by
    have he (w) (hw : w ∈ ball c (64*r)) :
        ‖envelope x p f S (update z j w) - envelope x p f (insert j S) z‖ ≤ 3*t := by
      simp only [envelope,cumulants]
      rw [add_sub_add_comm,add_sub_add_comm (moment _ _ _ _ _ 1)]
      exact (hi S j hj z hz w hw).total (by linarith)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (envelope x p f (insert j S) z) _).trans
    rw [norm_sub_rev _ (envelope x p f S (update z j c))]
    linarith [he _ (h.mem hp),he c (mem_ball_self (by linarith [h.pos]))]
  defect S j hj z hz := by
    have hm (n) : ∑ i, p i * moment x p f S (update z j (x i)) n =
        moment x p f (insert j S) z n :=
      (h.partial_insert hj _ _).symm
    exact cubic_defect h (hm 1) (hm 2) (hm 3) (by linarith : t ≤ 1/3)
      (fun i hp ↦ hi S j hj z hz _ (h.mem hp))

end
end
end Sudoku.AnalyticWeights
