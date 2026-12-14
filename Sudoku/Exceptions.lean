module

public import Sudoku.Central
public import Sudoku.MeanFlatness
import Mathlib.Tactic.Ring

/-! # A pole-free comparison with exceptional cells

Repeating each entry in an entire block preserves each absolute line mean.
In particular, sparse exceptional cells need not be sparse in absolute
number in the repeated matrix.
-/

namespace Sudoku
@[expose] public section
open Finset
noncomputable section
variable {m q : ℕ} {δ : ℝ} {z : Cell m → ℂ}

theorem sum_slots {R : Type} [CommSemiring R] (f : Fin m → R) :
    ∑ s, f (slotEquiv m s).1 = (m : R) ^ 2 * ∑ i, f i := by
  rw [Equiv.sum_comp (slotEquiv m) (fun s ↦ f s.1), Fintype.sum_prod_type]
  simp [Symbol, mul_sum]

theorem LineBound.block (h : LineBound (z - 1) δ) :
    (∀ i, ∑ j, ‖blockSquare z i j - 1‖ ≤ ((m ^ 3 : ℕ) : ℝ) * δ) ∧
    (∀ j, ∑ i, ‖blockSquare z i j - 1‖ ≤ ((m ^ 3 : ℕ) : ℝ) * δ) := by
  have ht (f : Fin m → ℝ) (hf : ∑ i, f i ≤ (m : ℝ) * δ) :
      ∑ s, f (slotEquiv m s).1 ≤ ((m ^ 3 : ℕ) : ℝ) * δ := by
    rw [sum_slots, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans_eq (by ring)
  exact ⟨fun i ↦ ht (fun k ↦ ‖z (k, (slotEquiv m i).1) - 1‖) (h.cols _),
    fun j ↦ ht (fun k ↦ ‖z ((slotEquiv m j).1, k) - 1‖) (h.rows _)⟩

theorem LineBound.nonzero (h : LineBound (z - 1) δ) (hd : δ ≤ 1 / 4096) :
    (permMatrix z).permanent ≠ 0 ∧ blockAverage z ≠ 0 := by
  have ht {n : ℕ} : (n : ℝ) * δ ≤ (n : ℝ) / 4096 := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  have hp : (blockSquare z).permanent ≠ 0 := permanent_ne_zero_of_means
    (fun i ↦ (h.block.1 i).trans ht) (fun j ↦ (h.block.2 j).trans ht)
  rw [blockSquare_permanent] at hp
  exact ⟨permanent_ne_zero_of_means (fun i ↦ (h.cols i).trans ht)
    (fun j ↦ (h.rows j).trans ht), div_ne_zero hp (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))⟩

theorem exceptions_nonzero (hm : 0 < m) (hd : 0 ≤ δ) (F : Finset (Cell m))
    (hnear : ∀ e ∉ F, ‖z e - 1‖ ≤ δ) (hfar : ∀ e ∈ F, ‖z e‖ ≤ 11 / 10)
    (hs : δ + 3 * F.card / (m : ℝ) ≤ 1 / 4096) :
    (permMatrix z).permanent ≠ 0 ∧ blockAverage z ≠ 0 :=
  (lineBound_exceptions hm hd F hnear hfar).nonzero hs

def meanRegion (m : ℕ) : Set (Cell m → ℂ) :=
  saturation fun z ↦ LineBound (z - 1) (1 / 4096)

theorem mem_meanRegion (h : LineBound (z - 1) δ) (hd : δ ≤ 1 / 4096) :
    z ∈ meanRegion m := by
  refine ⟨1, 1, fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero, ?_⟩
  rw [show rescale z 1 1 = z by funext e; simp [rescale]]
  have ht := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) m)
  exact ⟨fun i ↦ (h.rows i).trans ht, fun j ↦ (h.cols j).trans ht⟩

theorem meanRegion_nonzero (h : z ∈ meanRegion m) :
    (permMatrix z).permanent ≠ 0 ∧ blockAverage z ≠ 0 := by
  obtain ⟨a, b, _, _, hd⟩ := h
  exact nonzero_of_rescale (hd.nonzero le_rfl).1 (hd.nonzero le_rfl).2

theorem mean_comparison {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q) :
    (skeletonCount m : ℂ) =
      (skeletonMain m : ℂ) * tableAverage ζ q ((meanRegion m).indicator comparisonRatio) +
        regionTail ζ q (meanRegion m) :=
  skeleton_comparison hz hq _ (saturation_invariant _) (fun _ h ↦ (meanRegion_nonzero h).2)

end
end
end Sudoku
