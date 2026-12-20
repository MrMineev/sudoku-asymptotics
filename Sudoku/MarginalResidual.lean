module

public import Sudoku.PhaseLetters
public import Sudoku.MarginalSupport

/-! # The exact marginal has a small centring residual

After multiplying through by the permanent, the residual is just the
remainder of the letter expansion of the original matrix.
-/

namespace Sudoku.Network
@[expose] public section
open Finset Real
noncomputable section
variable {m n : ℕ}

theorem spike_minor (z : Cell (n+1) → ℂ) (j y : Fin (n+1)) :
    spike z j y = z (j,y) * (minor (permMatrix z) y j).permanent := by
  rw [spike,expand_change (A := permMatrix z) (j := j)
    (fun r l hl ↦ by simp [markedMatrix,permMatrix,hl])]
  simp [markedMatrix,ite_mul]

theorem expansion_error {A : Square ℂ (n+2)} (ha : UnitPhase A) (j y : Fin (n+2)) :
    ‖A.permanent - (∑ r, A r j) * (minor A y j).permanent‖ ≤
      Plan.variation A y * n.factorial := by
  have hu (r l) : ‖(minor (minor A y j) r l).permanent‖ ≤ (n.factorial : ℝ) := by
    simpa using permanent_damping ((ha.minor y j).minor r l)
      (le_refl (0 : ℝ)) (by norm_num)
  rw [letter_expansion A y j,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  have hv : ∑ r, ∑ l, ‖A y (skip j l) - A (skip y r) (skip j l)‖ ≤ Plan.variation A y := by
    rw [sum_comm,Plan.variation]
    apply le_trans _ (Plan.skip_sum_le j _ (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _))
    exact sum_le_sum fun l _ ↦ Plan.skip_sum_le y
      (fun r ↦ ‖A y (skip j l) - A r (skip j l)‖) (fun _ ↦ norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  rw [norm_mul,ha,one_mul,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hu r l) (norm_nonneg _)

theorem residual_product {z : Cell (n+2) → ℂ} (hz : ∀ e, ‖z e‖ = 1)
    (hp : (permMatrix z).permanent ≠ 0) (j y : Fin (n+2)) :
    ‖residual z (marginal z) j y‖ * ‖(permMatrix z).permanent‖ ≤
      Plan.variation (permMatrix z) y * n.factorial := by
  have he : residual z (marginal z) j y * (permMatrix z).permanent =
      z (j,y) * ((permMatrix z).permanent -
        (∑ r, permMatrix z r j) * (minor (permMatrix z) y j).permanent) := by
    rw [residual,marginal,spike_minor]
    change (z (j,y) - _ * ∑ r, z (j,r)) * _ = z (j,y) * (_ - (∑ r, z (j,r)) * _)
    field_simp
  rw [← norm_mul,he,norm_mul,hz,one_mul]
  exact expansion_error (fun i l ↦ hz (l,i)) j y

theorem marginal_residual {z : Cell m → ℂ} {δ : ℝ} (hm : 2 ≤ m)
    (hz : ∀ e, ‖z e‖ = 1) (hδ : 0 < δ)
    (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖) (j y : Fin m) :
    ‖residual z (marginal z) j y‖ ≤
      2 * Plan.variation (permMatrix z) y / ((m : ℝ)^2 * δ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hp)
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hg : ((n+2 : ℕ) : ℝ)^2 * (n.factorial : ℝ) ≤ 2 * (n+2).factorial := by
    rw [Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hf.le]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hf
  have hu := (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
    (residual_product hz hn j y)
  have ht := mul_le_mul_of_nonneg_left hg
    (mul_nonneg (norm_nonneg (residual z (marginal z) j y)) hδ.le)
  linarith only [hu,ht]

end
end
end Sudoku.Network
