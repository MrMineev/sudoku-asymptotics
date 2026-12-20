module

public import Sudoku.RelativeLetters
public import Sudoku.MeanFlatness

/-! # Relative deletion estimates without a lower bound on the normalized permanent -/

namespace Sudoku.Network
@[expose] public section
open Finset Real
noncomputable section
variable {n m : ℕ} {w W K : ℝ}

theorem envelope_mono (hw : 0 ≤ w) (hle : w ≤ W) (A : Square ℂ n) :
    Sudoku.envelope w A ≤ Sudoku.envelope W A := by
  induction n with
  | zero => simp [Sudoku.envelope]
  | succ n ih =>
    rcases envelope_cases w A with h | ⟨i,j,h⟩
    · rw [h]; exact norm_le_envelope _ _
    rw [h]
    exact (mul_le_mul hle (ih _) (envelope_nonneg _ _) (hw.trans hle)).trans
      (envelope_minor _ _ i j)

theorem Replaces.bound {A B : Square ℂ n} {I : Finset (Fin n)}
    (h : Replaces A B I K) (hw : 0 < w) (hk : 0 ≤ K) :
    ‖B.permanent‖ ≤ Sudoku.envelope w A * (K/w)^I.card := by
  induction n with
  | zero =>
    have he : I = ∅ := Subsingleton.elim _ _
    simp [he,Sudoku.envelope,Matrix.permanent_isEmpty]
  | succ n ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · have he : B = A := Matrix.ext fun i j ↦ h.1 j (by simp) i
      simpa [he] using norm_le_envelope w A
    let D := Sudoku.envelope w A * (K/w)^(remaining I j).card
    have hd : 0 ≤ D := mul_nonneg (envelope_nonneg _ _) (by positivity)
    have hu (i) : w * ‖(Sudoku.minor B i j).permanent‖ ≤ D := by
      apply (mul_le_mul_of_nonneg_left (ih (h.minor i j)) hw.le).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (envelope_minor w A i j) (by positivity)
    rw [remaining_card hj,pow_succ,← mul_assoc,← mul_div_assoc,le_div_iff₀ hw,
      mul_comm _ w,expand_column B j]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw.le).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.2 j hj) hd)
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    rw [norm_mul,mul_comm D,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

structure NearDisc (z : Cell m → ℂ) : Prop where
  dim : 2 ≤ m
  entry : ∀ e, ‖z e‖ ≤ 2
  budget : Budget (permMatrix z) (m / 128)

namespace NearDisc
variable {z : Cell m → ℂ}

theorem nonzero (h : NearDisc z) : (permMatrix z).permanent ≠ 0 :=
  permanent_ne_zero_of_means (fun i ↦ by linarith [h.budget.rows i])
    (fun j ↦ by linarith [h.budget.cols j])

theorem top (h : NearDisc z) : Sudoku.envelope (m / 128) (permMatrix z) =
    ‖(permMatrix z).permanent‖ := by
  have hm : 0 < m := lt_of_lt_of_le (by decide) h.dim
  exact h.budget.attain (by positivity) (by ring)

theorem centre (h : NearDisc z) (j y : Fin m) : m * ‖marginal z j y‖ ≤ 256 := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ n =>
    have hv := envelope_minor (((n+1:ℕ):ℝ)/128) (permMatrix z) y j
    rw [h.top] at hv
    have hu := (mul_le_mul_of_nonneg_left (norm_le_envelope _ _) (by positivity :
      0 ≤ ((n+1:ℕ):ℝ)/128)).trans hv
    rw [marginal,spike_minor,norm_div,norm_mul,← mul_div_assoc,
      div_le_iff₀ (norm_pos_iff.mpr h.nonzero)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.entry _) (norm_nonneg _))
      (Nat.cast_nonneg _)).trans
    linarith only [hu]

private theorem remainder {A : Square ℂ (n+2)} (ha : ∀ i j, ‖A i j‖ ≤ 2)
    (hw : 0 < w) (j y : Fin (n+2)) :
    w^2 * ‖A.permanent - (∑ r, A r j) * (minor A y j).permanent‖ ≤
      Plan.variation A y * (2 * Sudoku.envelope w A) := by
  have hv : ∑ r, ∑ l, ‖A y (skip j l) - A (skip y r) (skip j l)‖ ≤ Plan.variation A y := by
    rw [sum_comm,Plan.variation]
    apply le_trans _ (Plan.skip_sum_le j _ (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _))
    exact sum_le_sum fun l _ ↦ Plan.skip_sum_le y
      (fun r ↦ ‖A y (skip j l) - A r (skip j l)‖) (fun _ ↦ norm_nonneg _)
  rw [letter_expansion A y j,add_sub_cancel_left]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg w)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hv (mul_nonneg (by norm_num)
    (envelope_nonneg w A)))
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro r _
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (ha _ _) (norm_sum_le _ _)
    (norm_nonneg _) (by norm_num)) (sq_nonneg w)).trans
  rw [mul_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro l _
  have ht : w^2 * ‖(minor (minor A y j) r l).permanent‖ ≤ Sudoku.envelope w A := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (norm_le_envelope _ _)
      hw.le).trans (envelope_minor _ _ r l)) hw.le).trans (envelope_minor _ _ y j)
  rw [norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _))
  exact le_of_eq (by ring)

theorem residual_bound (h : NearDisc z) (j y : Fin m) :
    ‖residual z (marginal z) j y‖ ≤
      2 * Plan.variation (permMatrix z) y / ((m : ℝ)^2 * (1/32768)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h.dim
  have hp := h.nonzero
  have he : residual z (marginal z) j y * (permMatrix z).permanent =
      z (j,y) * ((permMatrix z).permanent -
        (∑ r, permMatrix z r j) * (minor (permMatrix z) y j).permanent) := by
    rw [residual,marginal,spike_minor]
    change (z (j,y) - _ * ∑ r, z (j,r)) * _ = z (j,y) * (_ - (∑ r, z (j,r)) * _)
    field_simp
  have hu := remainder (A := permMatrix z) (fun i l ↦ h.entry (l,i))
    (by positivity : 0 < ((n+2:ℕ):ℝ)/128) j y
  rw [h.top] at hu
  rw [le_div_iff₀ (by positivity),mul_comm]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hp)
  rw [mul_assoc,← norm_mul,he,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.entry _) (norm_nonneg _))
    (by positivity)).trans
  linarith only [hu]

end NearDisc
end
end
end Sudoku.Network
