module

public import Sudoku.RectangleSingle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two changed columns with a residual after one deletion -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network
open scoped Classical
noncomputable section
variable {n : ℕ} {w L : ℝ}

theorem residual_column {A B : Square ℂ n} (ha : Mild A w L (L+L))
    (hw : 0 < w) (hl : L ≤ 7)
    (j : Fin n) (h : ∀ r c, c ≠ j → A r c = B r c) :
    w * ‖B.permanent‖ ≤
      (‖∑ i, B i j‖ + 63 / w * ∑ i, ‖B i j‖) * Sudoku.envelope w A := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let C : Square ℂ (n+1) := A.updateCol j (fun i ↦ B i j + A i j)
    have he (r c) (hc : c ≠ j) : A r c = C r c := (Matrix.updateCol_ne hc).symm
    have ht : C.permanent - A.permanent = B.permanent := by
      rw [expand_change he,expand_column A j,expand_change h,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp [C,add_mul]
    have hu := ha.residual_change hw j he
    rw [ht] at hu
    simp only [C,Matrix.updateCol_self,add_sub_cancel_right] at hu
    apply hu.trans
    have := envelope_nonneg w A
    gcongr
    linarith

def columnMass (B : Square ℂ n) (j : Fin n) := ∑ i, ‖B i j‖

theorem pair_minor {A B : Square ℂ (n+1)} (ha : Mild A w L L)
    (hw : 0 < w) (hl : L ≤ 7) (j : Fin (n+1)) (l : Fin n)
    (h : ∀ r c, c ≠ j → c ≠ skip j l → A r c = B r c) (i : Fin (n+1)) :
    w^2 * ‖(minor B i j).permanent‖ ≤
      ((‖∑ r, B r (skip j l)‖ + 63/w * columnMass B (skip j l)) + ‖B i (skip j l)‖) *
        Sudoku.envelope w A := by
  have ht := residual_column (B := minor B i j) (ha.minor i j) hw hl l
    (fun r c hc ↦ h (skip i r) (skip j c) (skip_ne j c) (fun he ↦ hc (skip_inj j he)))
  have he : ∑ r, minor B i j r l = (∑ r, B r (skip j l)) - B i (skip j l) := by
    rw [sum_skip i (fun r ↦ B r (skip j l)),add_sub_cancel_left]
    rfl
  have hu : columnMass (minor B i j) l ≤ columnMass B (skip j l) :=
    Plan.skip_sum_le i (fun r ↦ ‖B r (skip j l)‖) (fun _ ↦ norm_nonneg _)
  rw [sq,mul_assoc]
  apply (mul_le_mul_of_nonneg_left ht hw.le).trans
  rw [he,mul_left_comm]
  apply mul_le_mul _ (envelope_minor w A i j)
    (mul_nonneg hw.le (envelope_nonneg _ _)) (by unfold columnMass; positivity)
  rw [add_right_comm]
  exact add_le_add (norm_sub_le _ _) (mul_le_mul_of_nonneg_left hu (by positivity))

theorem pair_columns {A B : Square ℂ n} (ha : Mild A w L L)
    (hw : 0 < w) (hn : (n:ℝ) = 128*w) (hl : L ≤ 7) {j k : Fin n} (hj : j ≠ k)
    (h : ∀ r c, c ≠ j → c ≠ k → A r c = B r c) :
    w^2 * ‖B.permanent‖ ≤
      (columnMass B j * (‖∑ r, B r k‖ + 63/w * columnMass B k) +
        ∑ r, ‖B r j‖ * ‖B r k‖) * ‖A.permanent‖ := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    have he : ∃ l, k = skip j l := by
      have hu : Equiv.swap 0 j k ≠ 0 := fun e ↦ hj (by
        apply (Equiv.swap 0 j).injective; rw [e,Equiv.swap_apply_right])
      obtain ⟨l,hl⟩ := Fin.exists_succ_eq_of_ne_zero hu
      exact ⟨l,by rw [skip,hl,Equiv.swap_apply_self]⟩
    obtain ⟨l,rfl⟩ := he
    rw [expand_column B j]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans
    rw [mul_sum,← ha.budget.attain hw hn,columnMass,sum_mul,← sum_add_distrib,sum_mul]
    apply sum_le_sum
    intro i _
    rw [norm_mul,mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (pair_minor ha hw hl j l h i) (norm_nonneg _)).trans_eq
    ring

theorem pair_ratio {A B : Square ℂ n} {m t : ℝ} (ha : Mild A w L L)
    (hw : 0 < w) (hn : (n:ℝ) = 128*w) (hl : L ≤ 7) {j k : Fin n} (hj : j ≠ k)
    (h : ∀ r c, c ≠ j → c ≠ k → A r c = B r c)
    (hm : 0 < m) (hmw : m ≤ 256*w) (ht : 1 ≤ t)
    (h₁ : columnMass B j ≤ 72) (h₂ : columnMass B k ≤ 72)
    (hc : m * ‖∑ r, B r k‖ ≤ 64*t)
    (hd : m * (∑ r, ‖B r j‖ * ‖B r k‖) ≤ 10000*t) :
    ‖B.permanent / A.permanent‖ ≤ 10^14 * t / m^3 := by
  have ht' : 0 < t := by linarith
  by_cases hz : A.permanent = 0
  · rw [hz,div_zero,norm_zero]; positivity
  have hr : m * (63 / w * columnMass B k) ≤ 1200000*t := by
    have hh : m * (63/w) ≤ 256 * 63 := by
      rw [← mul_div_assoc,div_le_iff₀ hw]; linarith
    rw [← mul_assoc]
    apply (mul_le_mul hh h₂ (by unfold columnMass; positivity) (by norm_num)).trans
    linarith
  have hx : m * (columnMass B j * (‖∑ r, B r k‖ + 63/w * columnMass B k) +
        ∑ r, ‖B r j‖ * ‖B r k‖) ≤ 100000000*t := by
    rw [mul_add,mul_left_comm,mul_add]
    apply (add_le_add (mul_le_mul h₁ (add_le_add hc hr)
      (by unfold columnMass; positivity) (by norm_num)) hd).trans
    linarith
  have hu := mul_le_mul_of_nonneg_left (pair_columns ha hw hn hl hj h) hm.le
  rw [← mul_assoc m _ ‖A.permanent‖] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rw [norm_div,div_le_div_iff₀ (norm_pos_iff.mpr hz) (by positivity)]
  have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hmw 2)
    (show 0 ≤ m * ‖B.permanent‖ by positivity)
  linarith only [hy,hv,show 0 ≤ t * ‖A.permanent‖ by positivity]

end
end
end Sudoku.Rect.Stack
