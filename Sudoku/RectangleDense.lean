module

public import Sudoku.RectangleCompress
public import Sudoku.RectangleThinCost
public import Sudoku.RectangleRemainders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sectors with a positive fraction of high rows -/

namespace Sudoku.Rect.ThinStack
@[expose] public section
open Compression Network Network.Masking Finset Real Filter
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ} {c γ η δ : ℝ}

def observed (f : Placement m h) (b : Fin k → Bool) (x : Stack.Labels m k) :=
  (U m k h:ℂ)⁻¹ * onStack f (fun i ↦ lifted m (b i)) (Stack.rows x)

theorem order_average (f : Placement m h) (b : Fin k → Bool) (x : Stack.Labels m k) :
    (Stack.tensor f (fun i ↦ part m (b i)) x : ℂ) =
      (Fintype.card (BoxOrder m h):ℂ)⁻¹ * ∑ σ, observed (permuted f σ) b x := by
  have := words_nonempty m
  have he (g : Placement m h) :
      (↑(𝔼 y : Fin k → X m, stackDensity g y * ∏ i, part m (b i) (x i) (y i)) : ℂ) =
        observed g b x := by
    simp only [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,NNRat.cast_pow,stackDensity,ite_mul,zero_mul,
      ← sum_filter,scale,inv_div,← mul_sum]
    rw [sum_subtype _ (p := fun y : Fin k → X m ↦ Admissible g y) (F := inferInstance)
      (by simp),div_eq_mul_inv,← mul_assoc,
      ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_sum,Complex.ofReal_prod,observed,onStack,Stack.rows,lifted_apply]
  unfold Stack.tensor Stack.stackTensor
  rw [← univ_product_univ,expect_product,expect_univ]
  simp only [NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,sampleDensity,he]

theorem observed_length (f : Placement m h) (b : Fin k → Bool) :
    lengthSq (observed f b) ≤ ((U m k h:ℝ)⁻¹)^2 *
      lengthSq (onStack f fun i ↦ lifted m (b i)) := by
  have hi : Function.Injective (Stack.rows (m := m) (k := k)) :=
    fun _ _ he ↦ funext fun i ↦ Subtype.ext (congrFun he i)
  simp only [lengthSq,observed,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sum_image (f := fun y ↦ ‖onStack f (fun i ↦ lifted m (b i)) y‖^2) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

theorem block_average (f : Placement m h) (b : Fin k → Bool) {B : ℝ}
    (he : ∀ g : Placement m h, (Compression.volume m ^ k)⁻¹ * lengthSq (observed g b) ≤ B) :
    Stack.block f b ≤ B := by
  have hh := length_average (fun σ ↦ observed (permuted f σ) b) _ (order_average f b)
    _ _ (by positivity : 0 ≤ (Compression.volume m ^ k)⁻¹) (fun _ ↦ he _)
  simpa only [Stack.block,Stack.cost,rms_sq,expect_univ,NNRat.smul_def,NNRat.cast_inv,
    NNRat.cast_natCast,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,NNRat.cast_pow,
    lengthSq,Complex.norm_real,Real.norm_eq_abs,sq_abs,Compression.volume] using hh

theorem block_compressed [NeZero m] (hc : Compressible c γ η m) (hh : h < m)
    (hk : k < m) (hη : 0 < η)
    (ht : ∀ f : Placement m h, ∀ A : Maps m k, (∀ i, Thin γ (A i)) →
      Compression.volume m ^ k * lengthSq (onStack f fun i ↦ tensor (A i)) ≤
        (U m k h:ℝ)^2 * exp (η * (m:ℝ)^3)) (f : Placement m h) (b : Fin k → Bool) :
    Stack.block f b ≤ discount c m ^ (Stack.pinned b).card * exp (2*η * (m:ℝ)^3) := by
  have hv := Compression.volume_pos m
  have hs : 0 < (U m k h:ℝ) := Nat.cast_pos.mpr (U_pos hh.le hk.le (Or.inr hk))
  have hd : 0 < discount c m := exp_pos _
  apply block_average
  intro g
  obtain ⟨A,ha,he⟩ := compress_grid hc g b
  apply (mul_le_mul_of_nonneg_left ((observed_length g b).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))) (by positivity)).trans
  let d := discount c m ^ (Stack.pinned b).card
  have hd' : 0 < d := by unfold d; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (ht g A ha)
    (show 0 ≤ d * exp (k * (η * (m:ℝ)^2)) / (U m k h:ℝ)^2 by positivity) |>.trans ?_)
  · unfold d
    exact le_of_eq (by field_simp)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),
    mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hd'.le
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le : (k:ℝ) ≤ m)
    (by positivity : 0 ≤ η * (m:ℝ)^2)]

theorem many : Stack.ManyEstimate := by
  intro δ hδ
  obtain ⟨c,hc,hh⟩ := hybrid_frame
  have hη : 0 < c*δ/4 := by positivity
  obtain ⟨γ,hγ,ht⟩ := normalized hη
  filter_upwards [hh,ht,compressible hc hγ hη,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/(c*δ)))]
    with m hv ht hm h0 hu k h hh hp hk f b hb
  let _ : NeZero m := ⟨h0.ne'⟩
  apply (block_compressed (hm hv) hh (by omega : k < m) hη (ht k h hh hp hk) f b).trans
  rw [discount,← exp_nat_mul,← exp_add,exp_le_exp]
  have he : 4 ≤ (m:ℝ)^2 * (c*δ) := (div_le_iff₀ (by positivity)).mp
    (hu.trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m))
  linarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ c * (m:ℝ)^2),
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) m)]

end
end
end Sudoku.Rect.ThinStack

namespace Sudoku.Rect.Stack

public theorem statement_of_sparse_tails (ha : DegreeEstimate) (hb : FewEstimate) :
    Statement := statement_of_tails ha hb ThinStack.many

end Sudoku.Rect.Stack
