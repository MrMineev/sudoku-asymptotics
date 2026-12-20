module

public import Sudoku.GradientIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of freezing selected coordinates above the narrow truncation

The reference row can already be anywhere in the enlarged polydisc.
This allows holomorphic contraction in the coordinates not frozen.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset Real
noncomputable section
variable {m : ℕ} {F : (Fin m → ℂ) → ℂ} {C R s : ℝ}

theorem GradientBound.freeze (h : GradientBound F C R) (hs : 64*s < R)
    {u v : Fin m → ℂ} (hu : ∀ i, ‖u i-1‖ ≤ 64*s)
    (S : Finset (Fin m)) (hv : ∀ i ∈ S, ‖v i-1‖ < R)
    (he : ∀ i ∉ S, v i = u i) :
    ‖F v‖ ≤ ‖F u‖ * exp (2*C * ∑ i ∈ S, max (64*s) ‖v i-1‖ ^ 2) := by
  let Z := fun (T : Finset (Fin m)) i ↦ if i ∈ T then v i else u i
  let D := fun i ↦ max (64*s) ‖v i-1‖
  have hz : Z S = v := by
    funext i
    by_cases hi : i ∈ S <;> simp [Z,hi,he]
  suffices ∀ T ⊆ S, ‖F (Z T)‖ ≤ ‖F u‖ * exp (2*C * ∑ i ∈ T, D i ^ 2) by
    simpa only [hz] using this S (Subset.refl _)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht
    rcases T.eq_empty_or_nonempty with rfl | hn
    · simp [Z]
    obtain ⟨j,hj,hm⟩ := exists_max_image T D hn
    have hl : 0 ≤ D j := le_max_of_le_right (norm_nonneg _)
    have hr : D j < R := max_lt hs (hv j (ht hj))
    have hx (A : Finset (Fin m)) (ha : A ⊆ T) (i) : ‖Z A i-1‖ ≤ D j := by
      by_cases hi : i ∈ A
      · simpa only [Z,ite_eq_left hi] using (le_max_right _ _).trans (hm i (ha hi))
      simpa only [Z,ite_eq_right hi] using (hu i).trans (le_max_left _ ‖v j-1‖)
    have h₁ := hx _ (erase_subset j T)
    have h₂ := hx T (Subset.refl _)
    have hd : ‖Z T j - Z (T.erase j) j‖ ≤ 2*D j := by
      apply (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
      rw [norm_sub_rev 1]
      linarith [h₁ j,h₂ j]
    apply (h.step hl hr h₁ h₂ j (fun i hi ↦ by simp [Z,hi])).1.trans
    apply (mul_le_mul_of_nonneg_right (ih _ (erase_ssubset hj) ((erase_subset _ _).trans ht))
      (exp_pos _).le).trans
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [exp_le_exp,← sum_erase_add _ _ hj,mul_add]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hd (mul_nonneg h.nonneg hl)).trans_eq
      (by ring))

end
end
end Sudoku.Rect
