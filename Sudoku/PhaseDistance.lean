module

public import Sudoku.Damping
public import Sudoku.TableAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distance from rank-one phases controls the Fourier integrand -/

namespace Sudoku
@[expose] public section
open Finset
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {D ρ : ℝ} {K : ℕ}

def PhaseDistanceAtLeast (z : Cell m → ℂ) (D : ℝ) : Prop :=
  ∀ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) → (∀ j, ‖b j‖ = 1) →
    D ≤ ∑ i, ∑ j, ‖z (i,j) - a i * b j‖ ^ 2

def PhaseOutliers (z : Cell m → ℂ) (ρ : ℝ) (K : ℕ) : Prop :=
  ∀ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) → (∀ j, ‖b j‖ = 1) →
    K ≤ (univ.filter fun e : Cell m ↦ ρ ≤ ‖z e - a e.1 * b e.2‖).card

theorem PhaseOutliers.distance (h : PhaseOutliers z ρ K) (hr : 0 ≤ ρ) :
    PhaseDistanceAtLeast z (K * ρ ^ 2) := by
  intro a b ha hb
  let f (e : Cell m) := ‖z e - a e.1 * b e.2‖
  let F := univ.filter fun e ↦ ρ ≤ f e
  calc
    _ ≤ (F.card : ℝ) * ρ ^ 2 := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (h a b ha hb)) (sq_nonneg _)
    _ = ∑ _e ∈ F, ρ ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ F, f e ^ 2 := sum_le_sum fun _ he ↦
      pow_le_pow_left₀ hr (mem_filter.mp he).2 _
    _ ≤ ∑ e, f e ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ = _ := Fintype.sum_prod_type _

theorem PhaseDistanceAtLeast.energy (h : PhaseDistanceAtLeast z D) (hz : ∀ e, ‖z e‖ = 1) :
    (m : ℝ) ^ 2 * D ≤ rectEnergy (permMatrix z) := by
  have hp (i j) : D ≤ load (permMatrix z) i j := by
    let a (l) := z (l,i)
    let b (k) := z (j,k) / z (j,i)
    have hn : z (j,i) ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    apply (h a b (fun l ↦ hz _) (fun k ↦ by simp [b, hz])).trans_eq
    rw [load, sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    have he : z (l,k) - a l * b k =
        (z (j,i) * z (l,k) - z (l,i) * z (j,k)) / z (j,i) := by
      unfold a b
      field_simp
    rw [he, norm_div, hz, div_one]
    rfl
  apply le_trans _ (sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ hp i j)
  simp [sq, mul_assoc]

theorem integrand_decay (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (h : PhaseDistanceAtLeast z D) :
    ‖integrand z‖ ≤ Real.exp (-(m : ℝ) * D / 128) := by
  let t := 1 / (128 * (m : ℝ) ^ 3)
  have ht : t * (m : ℝ) ^ 3 ≤ 1 / 128 := by unfold t; field_simp; exact le_rfl
  have ha : UnitPhase (permMatrix z) := fun i j ↦ hz (j,i)
  have hu := permanent_damping ha (by unfold t; positivity) ht
  have hf : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : ‖(permMatrix z).permanent / (m.factorial : ℂ)‖ ≤
      Real.exp (-(t * rectEnergy (permMatrix z))) := by
    rw [norm_div, Complex.norm_natCast, Real.exp_neg, ← one_div,
      div_le_div_iff₀ hf (Real.exp_pos _), one_mul]
    exact hu
  have he : ‖∏ e, z e ^ m‖ = 1 := by simp [norm_prod, norm_pow, hz]
  rw [integrand, norm_div, he, div_one, norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) hd _).trans
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_pow]
  have hr := mul_le_mul_of_nonneg_left (h.energy hz) (by unfold t; positivity : 0 ≤ (m : ℝ) ^ 2 * t)
  have hh : (m : ℝ) ^ 2 * t * ((m : ℝ) ^ 2 * D) = m * D / 128 := by
    unfold t
    field_simp
  linarith

end
end
end Sudoku
