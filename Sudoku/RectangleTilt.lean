module

public import Sudoku.RectangleCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar Poisson bounds uniform in the dummy multiplicity

The loss of concentration is proportional to the number of copies, but
the Poisson mean is at least half of `m` times that number.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset Real Mesh
open scoped Classical
noncomputable section
variable {m k h q μ w : ℕ} {ζ : ℂ} {ρ : ℝ}

theorem copies_bound (hh : h < m) (hk : k+1 < m) (e : Index m k) :
    1 ≤ copies m e.1 ∧ m * copies m e.1 ≤ 2 * target m k h e := by
  rcases e with ⟨_|i,c⟩
  · simp only [copies,target]
    have := Nat.mul_le_mul_left m (show 2 ≤ m-k by omega)
    omega
  · simp [copies,target]; omega

theorem scalar_charged [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 100000000000 ≤ m)
    (hn : m ≤ μ) (hw : m*w ≤ 2*μ) (hq : 4*μ < q) :
    scalar ζ q (μ - 5632000000*(w:ℝ)) ≤ q * (Mesh.mass μ * exp (23000000000/m)) := by
  let n := μ - 5632000000*w
  have hw' := Nat.mul_le_mul_right w hm
  have h₁ : 0 < n := by unfold n; omega
  have h₂ : n ≤ μ := Nat.sub_le _ _
  have h₃ : (μ:ℝ) ≤ 2*n := by exact_mod_cast (show μ ≤ 2*n by unfold n; omega)
  have h₄ : (m:ℝ)*w ≤ 2*μ := by exact_mod_cast hw
  have h₅ : (n:ℝ) = μ - 5632000000*(w:ℝ) := by
    unfold n; rw [Nat.cast_sub (by omega)]; norm_num
  have hc : (μ:ℝ) ≤ (22600000000/(m:ℝ) + 1)^2 * n := by
    have hp : 1 ≤ 22600000000/(m:ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_self_pow₀ hp (by decide : 2 ≠ 0))
      (Nat.cast_nonneg _))
    rw [add_mul,one_mul,← sub_le_iff_le_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [h₃,h₄,congrArg (fun x ↦ (m:ℝ)*x) h₅,Nat.cast_nonneg (α := ℝ) n]
  apply (scalar_mass hz h₁ (by omega) h₅.le).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_right (mass_ratio h₁ h₂ (by positivity) hc) (exp_pos _).le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_pos (by omega)).le
  apply (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  field_simp
  linarith [show (m:ℝ) ≤ μ by exact_mod_cast hn,Nat.cast_nonneg (α := ℝ) n]

def penalty (m w : ℕ) (ρ : ℝ) (x : ℂ) :=
  if ρ ≤ ‖x - 1‖ then (w:ℝ)*tilt m ρ else 0

def charged (m μ w : ℕ) (ρ : ℝ) (x : ℂ) :=
  exp (2816000000 * ((w:ℝ)*‖x-1‖^2) + penalty m w ρ x) * ‖poissonWeight μ x‖

theorem charged_le (hm : 100000000000 ≤ m) (hn : m ≤ μ) (hw : m*w ≤ 2*μ)
    (hp : 1 ≤ w) (hr : 0 ≤ ρ) {x : ℂ} (hu : ‖x‖ = 1) :
    charged m μ w ρ x ≤ exp (1/μ) / Mesh.mass μ *
      (kernel (μ - 5632000000*(w:ℝ)) x + exp (-tilt m ρ) * kernel (μ/5) x) := by
  rw [charged]
  apply (mul_le_mul_of_nonneg_left (poisson_decay (by omega : 10 ≤ μ) hu) (exp_pos _).le).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (exp_pos _).le (mass_pos (by omega)).le)
  unfold kernel penalty
  split
  · next h =>
    apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [← exp_add,← exp_add,exp_le_exp,Scaling.phase_sq hu]
    have hx : 0 ≤ 1-x.re := sub_nonneg.mpr ((Complex.re_le_norm x).trans_eq hu)
    have h₁ : (m:ℝ)*w ≤ 2*μ := by exact_mod_cast hw
    have h₂ : 100000000000*(w:ℝ) ≤ 2*μ :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg _)).trans h₁
    have h₃ : ρ^2 ≤ 2*(1-x.re) := (pow_le_pow_left₀ hr h 2).trans_eq (Scaling.phase_sq hu)
    have h₄ : (1:ℝ) ≤ w := by exact_mod_cast hp
    unfold tilt
    linarith only [mul_le_mul_of_nonneg_right h₁ hx,mul_le_mul_of_nonneg_right h₂ hx,
      mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (m:ℝ)*w),
      mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (m:ℝ)*ρ^2),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) μ) hx]
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← exp_add,Scaling.phase_sq hu]
    exact le_of_eq (congrArg exp (by ring))

theorem charged_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 100000000000 ≤ m)
    (hn : m ≤ μ) (hw : m*w ≤ 2*μ) (hp : 1 ≤ w) (hq : 4*μ < q)
    (hr : 0 ≤ ρ) (ht : log m + 1 ≤ tilt m ρ) :
    (∑ i : Fin q, charged m μ w ρ (ζ ^ i.val)) ≤ q * exp (23000000002/m) := by
  have hμ := mass_pos (show 0 < μ by omega)
  refine (sum_le_sum (s := univ) fun i _ ↦ charged_le hm hn hw hp hr
    (by simp [hz.norm'_eq_one (NeZero.ne q)] : ‖ζ ^ (i:Fin q).val‖ = 1)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (add_le_add (scalar_charged hz hm hn hw hq)
    (mul_le_mul_of_nonneg_left (broad hz (by omega : 20000000000 ≤ μ) hq)
      (exp_pos (-tilt m ρ)).le)) (div_nonneg (exp_pos _).le hμ.le)).trans
  have hl : exp (-tilt m ρ + 1) ≤ 1/m := by
    rw [one_div,← exp_log (by positivity : 0 < (m:ℝ)),← exp_neg,exp_le_exp]
    linarith
  have he : exp (23000000000/m) + exp (-tilt m ρ + 1) ≤ exp (23000000001/m) := by
    rw [show (23000000001:ℝ)/m = 23000000000/m + 1/m by ring,exp_add (23000000000/m)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
    linarith only [hl,mul_le_mul_of_nonneg_right
      (one_le_exp_iff.mpr (by positivity : 0 ≤ (23000000000:ℝ)/m))
      (by positivity : 0 ≤ (1:ℝ)/m)]
  calc
    _ = q * (exp (1/μ) * (exp (23000000000/m) + exp (-tilt m ρ + 1))) := by
      rw [exp_add]; field_simp
    _ ≤ q * (exp (1/μ) * exp (23000000001/m)) := by gcongr
    _ ≤ _ := by
      rw [← exp_add]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [exp_le_exp]
      rw [show (23000000002:ℝ)/m = 1/m + 23000000001/m by ring]
      gcongr

end
end
end Sudoku.Rect
