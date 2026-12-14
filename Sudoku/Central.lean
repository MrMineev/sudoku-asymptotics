module

public import Sudoku.Scaling
public import Sudoku.TableAverage
public import Sudoku.Flatness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An invariant comparison region with no zeros of either permanent -/

namespace Sudoku
@[expose] public section
open Finset
noncomputable section
variable {m q : ℕ} {z : Cell m → ℂ}

def slotEquiv (m : ℕ) : Fin (m ^ 3) ≃ Slots m :=
  (Fintype.equivFinOfCardEq (card_slots m)).symm

def blockSquare (z : Cell m → ℂ) : Square ℂ (m ^ 3) :=
  (blockMatrix z).submatrix (slotEquiv m) (slotEquiv m)

theorem blockSquare_permanent (z : Cell m → ℂ) :
    (blockSquare z).permanent = (blockMatrix z).permanent := by
  let e := slotEquiv m
  unfold Matrix.permanent
  rw [← Equiv.sum_comp e.permCongr (fun σ ↦ ∏ s, blockMatrix z (σ s) s)]
  apply sum_congr rfl
  intro σ _
  rw [← Equiv.prod_comp e (fun s ↦ blockMatrix z (e.permCongr σ s) s)]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

def CenteredAtOne (z : Cell m → ℂ) : Prop :=
  (∀ i, ∑ j, (z (i,j) - 1) = 0) ∧ (∀ j, ∑ i, (z (i,j) - 1) = 0)

def saturation (P : (Cell m → ℂ) → Prop) : Set (Cell m → ℂ) :=
  {z | ∃ a b : Fin m → ℂ, (∀ i, a i ≠ 0) ∧ (∀ j, b j ≠ 0) ∧
    P (rescale z a b)}

def central (m : ℕ) : Set (Cell m → ℂ) :=
  saturation fun z ↦ CenteredAtOne z ∧ Near (permMatrix z) (1 / 20)

theorem mem_central (hm : 0 < m) (hz : ∀ e, ‖z e - 1‖ ≤ 1 / 220) :
    z ∈ central m := by
  have hl (f : Fin m → Cell m) : ∑ i, ‖(z - 1) (f i)‖ ≤ (m : ℝ) * (1 / 220) :=
    (sum_le_sum (s := univ) fun i _ ↦ hz (f i)).trans (by simp)
  obtain ⟨a, b, h⟩ := scale_lines (z := z) hm (by norm_num : (0 : ℝ) ≤ 1 / 220)
    (by norm_num) ⟨fun i ↦ hl (fun j ↦ (i,j)), fun j ↦ hl (fun i ↦ (i,j))⟩
  obtain ⟨ha, hb⟩ := h.nonzero (by norm_num)
  refine ⟨a, b, ha, hb, ⟨h.rows, h.cols⟩, fun i j ↦ ?_⟩
  exact (h.deviation (by norm_num) (j,i)).trans (by linarith [hz (j,i)])

theorem rescale_rescale (z : Cell m → ℂ) (a b c d : Fin m → ℂ) :
    rescale (rescale z a b) c d = rescale z (a * c) (b * d) := by
  funext e
  simp only [rescale, Pi.mul_apply]
  ring

theorem saturation_invariant (P : (Cell m → ℂ) → Prop) (z : Cell m → ℂ) (a b : Fin m → ℂ)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    rescale z a b ∈ saturation P ↔ z ∈ saturation P := by
  constructor
  · rintro ⟨c, d, hc, hd, hu⟩
    rw [rescale_rescale] at hu
    exact ⟨a * c, b * d, fun i ↦ mul_ne_zero (ha i) (hc i),
      fun j ↦ mul_ne_zero (hb j) (hd j), hu⟩
  · rintro ⟨c, d, hc, hd, hu⟩
    refine ⟨c / a, d / b, fun i ↦ div_ne_zero (hc i) (ha i),
      fun j ↦ div_ne_zero (hd j) (hb j), ?_⟩
    rw [rescale_rescale, show a * (c / a) = c by funext i; exact mul_div_cancel₀ _ (ha i),
      show b * (d / b) = d by funext j; exact mul_div_cancel₀ _ (hb j)]
    exact hu

theorem central_invariant (z : Cell m → ℂ) (a b : Fin m → ℂ)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    rescale z a b ∈ central m ↔ z ∈ central m :=
  saturation_invariant _ z a b ha hb

theorem nonzero_of_rescale {a b : Fin m → ℂ}
    (hp : (permMatrix (rescale z a b)).permanent ≠ 0)
    (hu : blockAverage (rescale z a b) ≠ 0) :
    (permMatrix z).permanent ≠ 0 ∧ blockAverage z ≠ 0 := by
  rw [permanent_rescale] at hp
  rw [block_rescale] at hu
  constructor
  · intro he
    simp [he] at hp
  · intro he
    simp [he] at hu

theorem central_nonzero (hz : z ∈ central m) :
    (permMatrix z).permanent ≠ 0 ∧ blockAverage z ≠ 0 := by
  obtain ⟨a, b, _, _, _, h⟩ := hz
  have hb : Near (blockSquare (rescale z a b)) (1 / 20) :=
    fun i j ↦ h (slotEquiv m i).1 (slotEquiv m j).1
  have hp := permanent_ne_zero h le_rfl
  have ht := permanent_ne_zero hb le_rfl
  rw [blockSquare_permanent] at ht
  have hu : blockAverage (rescale z a b) ≠ 0 :=
    div_ne_zero ht (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact nonzero_of_rescale hp hu

theorem central_comparison {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q) :
    (skeletonCount m : ℂ) =
      (skeletonMain m : ℂ) * tableAverage ζ q ((central m).indicator comparisonRatio) +
        regionTail ζ q (central m) :=
  skeleton_comparison hz hq _ central_invariant (fun _ h ↦ (central_nonzero h).2)

end
end
end Sudoku
