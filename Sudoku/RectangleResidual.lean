module

public import Sudoku.RectangleMeans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Residuals after deleting a column and after changing the table margins -/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {s : Symbol m} {z : Array m k} {L : ℝ}

theorem size_lower (hm : 2 ≤ m) (f : Placement m h) (s : Symbol m) :
    m ≤ 2 * size f s := by
  rw [size,allowed_card]; split <;> omega

theorem permitted_sum (f : Placement m h) (s : Symbol m) {R : Type} [AddCommMonoid R]
    (g : Fin m → R) :
    (∑ i : Allowed f s, g i.val) +
      (∑ i ∈ univ.filter (fun i ↦ ¬ permits f s i), g i) = ∑ i, g i := by
  rw [← sum_subtype (univ.filter (permits f s)) (by intro c; simp [permits]) g]
  exact sum_filter_add_sum_filter_not _ _ _

theorem Centred.view_mild (hz : Centred z L) (hm : 2 ≤ m) (hl : 0 ≤ L)
    (b : Fin k ↪ Allowed f s) :
    Mild (permMatrix (z ∘ view b)) ((size f s:ℝ)/128) L L := by
  have hn : (m:ℝ) ≤ 2 * size f s := by exact_mod_cast size_lower hm f s
  have ht (r) : freq (slot b) r ≤ copies m r := by
    cases r with
    | some i => rw [freq_slot,copies]
    | none => rw [freq_none,copies,allowed_card]; split <;> omega
  have hs (g : Option (Fin k) → ℂ) :
      (∑ i, g (slot b (number f s i))) + ((m - size f s : ℕ):ℂ)*g none =
        ∑ r, (copies m r:ℂ)*g r := by
    rw [Equiv.sum_comp (number f s) (fun j ↦ g (slot b j)),sum_freq (slot b) g,
      Fintype.sum_option,Fintype.sum_option]
    have he : freq (slot b) none + (m - size f s) = copies m (none : Option (Fin k)) := by
      have hk : k ≤ size f s := by
        simpa using Fintype.card_le_of_injective _ b.injective
      have hu : size f s ≤ m := by rw [size,allowed_card]; split <;> omega
      rw [freq_none,copies]
      change size f s - k + _ = _
      omega
    rw [← he,Nat.cast_add]
    simp only [freq_slot,copies]
    ring
  have hr (c) : ∑ j, ‖z (slot b (number f s j),c) - 1‖ ≤ (size f s:ℝ)/128/32 := by
    let g (r) := ‖z (r,c)-1‖
    rw [Equiv.sum_comp (number f s) (fun j ↦ g (slot b j)),sum_freq (slot b) g]
    refine (sum_le_sum (s := univ) fun r _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (ht r)) (norm_nonneg _)).trans ?_
    linarith [hz.colBudget c]
  have hc (r) : ∑ i, ‖z (r,(number f s i).val) - 1‖ ≤ (size f s:ℝ)/128/32 := by
    rw [Equiv.sum_comp (number f s) (fun i ↦ ‖z (r,i.val) - 1‖)]
    refine (le_add_of_nonneg_right (sum_nonneg (s := univ.filter (fun i ↦ ¬ permits f s i))
      fun i _ ↦ norm_nonneg (z (r,i) - 1))).trans ?_
    rw [permitted_sum f s (fun i ↦ ‖z (r,i)-1‖)]
    linarith [hz.rowBudget r]
  refine ⟨⟨fun i ↦ hr (number f s i).val,fun j ↦ hc (slot b (number f s j))⟩,
    fun i j ↦ hz.near _,?_,?_⟩
  · intro i
    let c := (number f s i).val
    have he := hs (fun r ↦ z (r,c) - 1)
    rw [hz.cols,add_eq_zero_iff_eq_neg] at he
    change ‖∑ j, (z (slot b (number f s j),c)-1)‖ ≤ L
    rw [he,norm_neg,norm_mul,Complex.norm_natCast]
    have hu : ((m-size f s:ℕ):ℝ) ≤ 1 := by
      exact_mod_cast (show m - size f s ≤ 1 by rw [size,allowed_card]; split <;> omega)
    exact (mul_le_mul hu (hz.near _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro j
    let r := slot b (number f s j)
    change ‖∑ i, (z (r,(number f s i).val)-1)‖ ≤ L
    rw [Equiv.sum_comp (number f s) (fun i ↦ z (r,i.val) - 1)]
    have he := permitted_sum f s (fun i ↦ z (r,i)-1)
    rw [hz.rows,add_eq_zero_iff_eq_neg] at he
    rw [he,norm_neg]
    let S := univ.filter (fun i ↦ ¬ permits f s i)
    have hu : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      unfold permits at hi' hj'
      push Not at hi' hj'
      obtain ⟨p,hp,rfl⟩ := hi'
      obtain ⟨q,hq,rfl⟩ := hj'
      rw [f.injective (hp.trans hq.symm)]
    refine (norm_sum_le _ _).trans ((sum_le_sum (s := S) fun i _ ↦ hz.near (r,i)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left hl (by exact_mod_cast hu)

theorem row_units (hh : h < m) (hk : k < m) (r : Option (Fin k)) :
    rows m k h r + (if r = none then m*h else 0) = m^2 * copies m r := by
  cases r with
  | some i => simp [rows,deg,target,copies,sq]
  | none =>
    simp only [rows,deg,target,copies,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,↓reduceIte]
    rw [← Nat.mul_add,Nat.sub_add_cancel (hh.le.trans (Nat.le_mul_of_pos_right _ (by omega))),
      sq,mul_assoc]

theorem Centred.table_mild (hz : Centred z L) (hh : h < m) (hk : k < m) (hl : 0 ≤ L) :
    Mild (matrix hh hk z) ((volume m h:ℝ)/128) L ((m:ℝ)^2*L) := by
  let a := label (rowEquiv hh hk)
  let b := label (colEquiv hh hk)
  have hu : m*h ≤ m^2 := by rw [sq]; gcongr
  have hv : (m:ℝ)^2 ≤ 2 * ((m^2-h:ℕ):ℝ) := by
    have ht : m^2 ≤ 2*(m^2-h) := by
      by_cases hm : m = 1
      · subst m; simp [show h = 0 by omega]
      have := Nat.mul_le_mul_left m (show 2 ≤ m by omega)
      rw [sq]; omega
    exact_mod_cast ht
  have hx (c) : freq b c = m^2-h := by unfold b; rw [freq_label,Rect.cols,target_col hh hk]
  have he (r) := row_units hh hk r
  have hr (j) : freq a j = Rect.rows m k h j := freq_label _ _
  refine ⟨⟨?_,?_⟩,fun _ _ ↦ hz.near _,?_,?_⟩
  · intro i
    change ∑ j, ‖z (a j,b i)-1‖ ≤ _
    rw [sum_freq a (fun r ↦ ‖z (r,b i)-1‖)]
    have ht (r) : (freq a r:ℝ) ≤ (m:ℝ)^2 * copies m r := by
      exact_mod_cast (show freq a r ≤ m^2 * copies m r by rw [hr]; have := he r; omega)
    refine (sum_le_sum (s := univ) fun r _ ↦ mul_le_mul_of_nonneg_right
      (ht r) (norm_nonneg (z (r,b i)-1))).trans ?_
    simp only [mul_assoc,← mul_sum,volume,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (hz.colBudget (b i)) (sq_nonneg (m:ℝ))).trans
      (by linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) m)])
  · intro j
    change ∑ i, ‖z (a j,b i)-1‖ ≤ _
    rw [sum_freq b (fun c ↦ ‖z (a j,c)-1‖)]
    simp only [hx,← mul_sum]
    rw [volume,Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left (hz.rowBudget (a j))
      (Nat.cast_nonneg (α := ℝ) (m^2-h)),show 0 ≤ (m:ℝ)*((m^2-h:ℕ):ℝ) by positivity]
  · intro i
    let g (r) := z (r,b i) - 1
    have ht : (∑ r, (freq a r:ℂ)*g r) + (m*h:ℕ)*g none = 0 := by
      have hd (r) : (freq a r:ℂ) + (if r = none then ((m*h:ℕ):ℂ) else 0) =
          (m:ℂ)^2 * copies m r := by rw [hr]; exact_mod_cast he r
      have H := congrArg (fun x : ℂ ↦ (m:ℂ)^2*x) (hz.cols (b i))
      simp only [mul_sum,← mul_assoc,← hd,add_mul,sum_add_distrib,ite_mul,zero_mul,
        sum_ite_eq',mem_univ,↓reduceIte,mul_zero] at H
      exact H
    change ‖∑ j, g (a j)‖ ≤ _
    rw [sum_freq a g,add_eq_zero_iff_eq_neg.mp ht,norm_neg,norm_mul,Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast hu) (hz.near _) (norm_nonneg _) (sq_nonneg _)
  · intro j
    change ‖∑ i, (z (a j,b i)-1)‖ ≤ _
    rw [sum_freq b (fun c ↦ z (a j,c)-1)]
    simp only [hx,← mul_sum,hz.rows,mul_zero,norm_zero]
    positivity

end
end
end Sudoku.Rect
