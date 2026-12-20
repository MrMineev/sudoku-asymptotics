module

public import Sudoku.RectangleResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two logarithmic derivatives agree up to a weighted one-norm error -/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h n : ℕ} {f : Placement m h} {s : Symbol m} {z : Array m k} {L D : ℝ}

theorem scaled_response {A : Square ℂ n} (ha : Mild A ((n:ℝ)/128) L D)
    (hn : 0 < n) (hd : (m:ℝ) * (196608 * L + 196736 * D) ≤ 1000000 * L * n)
    (V : Square ℂ n) :
    (m:ℝ) * ‖response A V - (∑ j, ∑ i, V i j) / n‖ ≤
      1000000 * L * ((∑ j, ∑ i, ‖V i j‖) / n) := by
  have hp : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ht := residual_response ha V
  let S := ∑ j, ∑ i, V i j
  rw [show (n:ℂ)^2 * response A V - n*S =
    (n:ℂ)^2 * (response A V - S/n) by field_simp,
    norm_mul,norm_pow,Complex.norm_natCast] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ ∑ j, ∑ i, ‖V i j‖)).trans_eq
    (by field_simp)

def drift (b : Draw f k) (hh : h < m) (hk : k < m) (z v : Array m k) :=
  (∑ s, response (permMatrix (z ∘ view (b s))) (permMatrix (v ∘ view (b s)))) -
    response (matrix hh hk z) (matrix hh hk v)

def weighted (v : Array m k) := ∑ e, (copies m e.1:ℝ) * ‖v e‖

theorem Centred.drift_bound (hz : Centred z L) (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hl : 0 ≤ L) (b : Draw f k) (v : Array m k) :
    ‖drift b hh hk z v‖ ≤ 2000000 * L * weighted v := by
  let p (s) := response (permMatrix (z ∘ view (b s))) (permMatrix (v ∘ view (b s)))
  let t := response (matrix hh hk z) (matrix hh hk v)
  let u := ∑ e, (target m k h e:ℂ) * v e
  let w (e) := ‖v e‖
  let W := ∑ e, (target m k h e:ℝ) * w e
  have hu (s) : (m:ℝ)*‖p s - sumView (b s) v‖ ≤ 1000000 * L * sumView (b s) w := by
    have hn := size_lower hm f s
    have he : (m:ℝ) ≤ 2 * size f s := by exact_mod_cast hn
    have hd : (m:ℝ)*(196608*L+196736*L) ≤ 1000000*L*size f s := by
      linarith only [mul_le_mul_of_nonneg_right he hl,show 0 ≤ L*size f s by positivity]
    simp only [sumView,Fintype.sum_prod_type]
    exact scaled_response (hz.view_mild hm hl (b s)) (by omega) hd _
  have hp : (m:ℝ)*‖(∑ s, p s) - u‖ ≤ 1000000 * L * W := by
    unfold u W
    rw [← sum_view hm hh hk b v,← sum_view hm hh hk b w,← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun s _ ↦ hu s
  have ht : (m:ℝ)*‖t - u‖ ≤ 1000000 * L * W := by
    have hn : (m:ℝ)^2 ≤ 2 * ((m^2-h:ℕ):ℝ) := by
      have : 2*m ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right m hm
      exact_mod_cast (show m^2 ≤ 2*(m^2-h) by omega)
    have hm' : (1:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast Nat.one_le_pow 2 m (by omega)
    have hd : (m:ℝ)*(196608*L+196736*((m:ℝ)^2*L)) ≤ 1000000*L*volume m h := by
      rw [volume,Nat.cast_mul]
      have hn' : 0 ≤ (m:ℝ)*L := by positivity
      linarith only [mul_le_mul_of_nonneg_right hn hn',
        mul_le_mul_of_nonneg_right hm' hn',hn']
    unfold u W
    rw [← sum_table hh hk v,← sum_table hh hk w]
    exact scaled_response (hz.table_mild hh hk hl) (volume_pos hh) hd (matrix hh hk v)
  have hw : W ≤ (m:ℝ)*weighted v := by
    unfold W weighted
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    rw [← mul_assoc]
    have he : target m k h e ≤ m * copies m e.1 := by
      rcases e with ⟨_|i,c⟩ <;> simp [target,copies]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m)
  change (m:ℝ)*‖(∑ s, p s) - t‖ ≤ _
  rw [← sub_sub_sub_cancel_right _ _ u]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg _)).trans
  linarith only [hp,ht,mul_le_mul_of_nonneg_left hw hl]

end
end
end Sudoku.Rect
