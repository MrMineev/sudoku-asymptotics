module

public import Sudoku.LocalRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Frobenius bound for the first variation of the permanent

Choose the reference row separately for each column to minimize the local
cost. Centring the direction removes the constant part of the minor vector.
-/

namespace Sudoku
@[expose] public section
open Finset Matrix
noncomputable section
variable {m n : ℕ}

def energy (E : Square ℂ m) : ℝ := ∑ i, ∑ j, ‖E i j‖ ^ 2

def charge (E : Square ℂ m) (j : Fin m) : ℝ := ∑ i, ‖E i j‖ * cost E i j

theorem charge_nonneg (E : Square ℂ m) (j : Fin m) : 0 ≤ charge E j :=
  sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (cost_nonneg E i j)

theorem charge_total (E : Square ℂ m) : ∑ j, charge E j ≤ 2 * energy E := by
  unfold charge energy
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  have h : (∑ j, ‖E i j‖) ^ 2 ≤ (m : ℝ) * ∑ j, ‖E i j‖ ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m ↦ (1 : ℝ)) (fun j ↦ ‖E i j‖)
  simp only [cost, mul_add, ← sq, sum_add_distrib, ← sum_mul]
  rw [two_mul]
  apply add_le_add le_rfl
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [← mul_assoc, mul_comm (m : ℝ), mul_assoc, ← mul_assoc (m : ℝ),
    mul_one_div_cancel hm.ne', one_mul, ← sq]
  exact h

def colVariation (A E : Square ℂ m) (j : Fin m) : ℂ :=
  (A.updateCol j (fun i ↦ E i j)).permanent / A.permanent

private theorem pivot_bound {A E : Square ℂ (n + 1)} (ha : Controlled A (1 / 20) 0)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (j : Fin (n + 1)) (hs : ∑ i, E i j = 0)
    (hp : ∀ i, cost E 0 j ≤ cost E i j) :
    ((n + 1 : ℕ) : ℝ) ^ 2 * ‖colVariation A E j‖ ≤ 8 * charge E j := by
  let M : ℝ := ((n + 1 : ℕ) : ℝ)
  let z := minorRatio A j
  let s := ∑ i, A i j * z i
  have hM : 0 < M := by unfold M; positivity
  have hl : 79 / 100 * M ≤ ‖s‖ :=
    weighted_lower le_rfl (fun i ↦ ha.near i j) (minor_flatness ha.near le_rfl j)
  have hs' : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) hl
  have hvar : colVariation A E j = (∑ i, E i j * z i) / s := by
    let B := A.updateCol j (fun i ↦ E i j)
    have h : ∀ r c, c ≠ j → A r c = B r c := fun _ _ hc ↦ (updateCol_ne hc).symm
    have ht := normalized_expansion h
    simp only [B, updateCol_self] at ht
    unfold s z
    rw [ht, normalized_expansion (A := A) (B := A) (j := j) (fun _ _ _ ↦ rfl),
      div_div_div_cancel_right₀ (permanent_ne_zero (ha.near.minor 0 j) le_rfl)]
    rfl
  have hu : M * ‖∑ i, E i j * z i‖ ≤ 6 * charge E j := by
    have ht : ∑ i, E i j * z i = ∑ i, E i j * (z i - 1) := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hs, sub_zero]
    rw [ht]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hM.le).trans
    rw [charge, mul_sum, mul_sum]
    apply sum_le_sum
    intro i _
    rw [norm_mul, mul_left_comm, mul_left_comm 6]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h : M * ‖z i - 1‖ ≤ 3 * (cost E i j + cost E 0 j) := local_ratio ha he j i
    linarith [hp i]
  rw [hvar, norm_div, ← mul_div_assoc, div_le_iff₀ hs']
  change M ^ 2 * _ ≤ _
  rw [sq, mul_assoc]
  apply (mul_le_mul_of_nonneg_left hu hM.le).trans
  have hc := charge_nonneg E j
  nlinarith [mul_le_mul_of_nonneg_right hl hc, mul_nonneg hM.le hc]

theorem column_variation_bound {A E : Square ℂ m} (ha : Controlled A (1 / 20) 0)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (j : Fin m) (hs : ∑ i, E i j = 0) :
    (m : ℝ) ^ 2 * ‖colVariation A E j‖ ≤ 8 * charge E j := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ n =>
    obtain ⟨i, _, hi⟩ := exists_min_image univ (fun i ↦ cost E i j) univ_nonempty
    let σ := Equiv.swap 0 i
    let B := A.submatrix σ id
    let F := E.submatrix σ id
    have hb : Controlled B (1 / 20) 0 := by
      refine ⟨fun r c ↦ ha.near (σ r) c, fun r ↦ ha.rows (σ r), fun c ↦ ?_⟩
      change ‖∑ r, (A (σ r) c - 1)‖ ≤ _
      rw [Equiv.sum_comp σ (fun r ↦ A r c - 1)]
      exact ha.cols c
    have hp (r) : cost F 0 j ≤ cost F r j := by
      change cost E (σ 0) j ≤ cost E (σ r) j
      rw [show σ 0 = i from Equiv.swap_apply_left _ _]
      exact hi _ (mem_univ _)
    have hsum : ∑ r, F r j = 0 := (Equiv.sum_comp σ (fun r ↦ E r j)).trans hs
    have hc : charge F j = charge E j := Equiv.sum_comp σ (fun r ↦ ‖E r j‖ * cost E r j)
    have hv : colVariation B F j = colVariation A E j := by
      have h : B.updateCol j (fun r ↦ F r j) =
          (A.updateCol j (fun r ↦ E r j)).submatrix σ id := by
        ext r c
        simp [B, F, updateCol_apply]
      rw [colVariation, h, permanent_permute_cols, show B = A.submatrix σ id from rfl,
        permanent_permute_cols]
      rfl
    rw [← hc, ← hv]
    exact pivot_bound hb (fun r c ↦ he (σ r) c) j hsum hp

def variation (A E : Square ℂ m) : ℂ := ∑ j, colVariation A E j

theorem variation_bound {A E : Square ℂ m} (ha : Controlled A (1 / 20) 0)
    (he : ∀ i j, ‖A i j - 1‖ ≤ ‖E i j‖) (hs : ∀ j, ∑ i, E i j = 0) :
    (m : ℝ) ^ 2 * ‖variation A E‖ ≤ 16 * energy E := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg (m : ℝ))).trans
  rw [mul_sum]
  apply (sum_le_sum fun j _ ↦ column_variation_bound ha he j (hs j)).trans
  rw [← mul_sum]
  linarith [charge_total E]

end
end
end Sudoku
