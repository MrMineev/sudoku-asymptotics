module

public import Sudoku.RectangleDouble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Empty rows preserve the two-copy Gram sum exactly -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Network.Letters
open scoped Classical ComplexConjugate
noncomputable section
variable {m k : ℕ}

def splitRows (hk : k ≤ m) : Fin k ⊕ Fin (m-k) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

def pad (hk : k ≤ m) (p : Marks m k) : Mask m :=
  Sum.elim p (fun _ ↦ ∅) ∘ (splitRows hk).symm

def front (hk : k ≤ m) (u : Network.Labels m) : Labels m k :=
  fun i ↦ u (splitRows hk (.inl i))

@[simp] theorem pad_left (hk : k ≤ m) (p : Marks m k) (i : Fin k) :
    pad hk p (splitRows hk (.inl i)) = p i := by simp [pad]

@[simp] theorem pad_right (hk : k ≤ m) (p : Marks m k) (i : Fin (m-k)) :
    pad hk p (splitRows hk (.inr i)) = ∅ := by simp [pad]

theorem pad_injective (hk : k ≤ m) : Function.Injective (pad hk) := by
  intro p q h
  funext i
  simpa using congrFun h (splitRows hk (.inl i))

theorem pad_total (hk : k ≤ m) (p : Marks m k) : markCount (pad hk p) = total p := by
  rw [markCount,← (splitRows hk).sum_comp,Fintype.sum_sum_type]
  simp [total]

theorem front_sum (hk : k ≤ m) (g : Labels m k → ℝ) :
    ∑ u : Network.Labels m, g (front hk u) =
      (Fintype.card (X m):ℝ)^(m-k) * ∑ u, g u := by
  let e := ((splitRows hk).symm.arrowCongr (Equiv.refl (X m))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  have he : ∑ u, g (front hk u) = ∑ a : Labels m k × Labels m (m-k), g a.1 :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [he,Fintype.sum_prod_type]
  simp [Labels,mul_sum]

theorem gram_empty (x y : X m) :
    |rowGram ∅ x y| = ((Fintype.card (X m):ℝ)⁻¹)^2 := by
  let := words_nonempty m
  simp [rowGram,Pinning.component_empty,Network.copies,sq]

def gramProduct (p : Marks m k) (x y : Labels m k) :=
  ∏ i, |rowGram (p i) (x i) (y i)|

theorem pad_gram (hk : k ≤ m) (p : Marks m k) (x y : Network.Labels m) :
    gramProduct (pad hk p) x y =
      gramProduct p (front hk x) (front hk y) * (((Fintype.card (X m):ℝ)⁻¹)^2)^(m-k) := by
  rw [gramProduct,← (splitRows hk).prod_comp,Fintype.prod_sum_type]
  simp only [pad_left,pad_right,gram_empty,prod_const,card_univ,Fintype.card_fin]
  rfl

theorem pad_sum (hk : k ≤ m) (p : Marks m k) (g : Labels m k → ℝ) :
    (∑ u, ∑ v, g u * g v * gramProduct p u v) =
      (∑ u, ∑ v, g (front hk u) * g (front hk v) * gramProduct (pad hk p) u v) := by
  let H (u : Labels m k) := ∑ v, g u * g v * gramProduct p u v
  have he (u : Network.Labels m) :
      ∑ v, g (front hk u) * g (front hk v) * gramProduct p (front hk u) (front hk v) =
        (Fintype.card (X m):ℝ)^(m-k) * H (front hk u) :=
    front_sum hk (fun v ↦ g (front hk u) * g v * gramProduct p (front hk u) v)
  simp only [pad_gram,← mul_assoc,← sum_mul,he,← mul_sum,front_sum hk H]
  let := words_nonempty m
  have hp : 0 < (Fintype.card (X m):ℝ) := by positivity
  change (∑ u, H u) = _
  rw [inv_pow,inv_pow,pow_right_comm]
  field_simp

theorem padded_energy (hk : k ≤ m) (F : Tests m k) (p : Marks m k) (g : Labels m k → ℂ)
    (he : ∀ x, F p x = ∑ y, g y * response p x y) :
    massSq F p ≤ ∑ u, ∑ v, ‖g (front hk u)‖ * ‖g (front hk v)‖ *
      gramProduct (pad hk p) u v := by
  rw [← pad_sum hk p (fun u ↦ ‖g u‖)]
  apply le_trans (Real.le_norm_self _)
  rw [← Complex.norm_real,response_energy F p g he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u _
  apply (norm_sum_le _ _).trans
  simp [gramProduct,norm_prod]

theorem padded_contraction (hk : k ≤ m) (d : Fin m) (F : Tests m k) (p : Marks m k)
    (g : Labels m k → ℂ) (he : ∀ x, F p x = ∑ y, g y * response p x y)
    (f : Symbol m → Fin m → ℝ) (hf : ∀ s y, 0 ≤ f s y)
    (B : Symbol m → ℝ)
    (hb : ∀ s, ((Network.active (pad hk p) s).card : ℝ) + ∑ y, (f s y)^2 ≤ B s)
    (A : ℝ) (hg : ∀ u, ‖g (front hk u)‖ ≤
      A * factors (pad hk p) f (Letters.restrict d (pad hk p) u)) :
    massSq F p ≤ A^2 * ((∏ s, (4 * B s)^(Network.active (pad hk p) s).card) *
      ((m * exp 1)^total p * ∏ i, rowWeight m (pad hk p i).card)) := by
  let q := pad hk p
  have ht := two_copies hf (fun i ↦ grouped_nn d (q i)) (grouped_pinned d q) hb
  rw [← grouped_sum d q (fun u v ↦ factors q f u * factors q f v)] at ht
  have hn (s) : 0 ≤ B s := le_trans (by positivity) (hb s)
  have hu := row_cost_explicit d q
  rw [pad_total] at hu
  apply (padded_energy hk F p g he).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_left hu (prod_nonneg fun s _ ↦
      pow_nonneg (mul_nonneg (by norm_num) (hn s)) _))) (sq_nonneg A))
  simp only [mul_sum]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (hg u) (hg v)
    (norm_nonneg _) ((norm_nonneg _).trans (hg u)))
    (show 0 ≤ gramProduct q u v from prod_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
  rw [mul_mul_mul_comm A _ A,← sq,mul_assoc]
  rfl

end
end
end Sudoku.Rect.Stack
