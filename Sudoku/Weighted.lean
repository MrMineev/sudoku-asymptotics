module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stability of a complex weighted sum near the all-ones vector

The ratio bound retains the unweighted sum of the change. For centred
matrices this sum can be much smaller than the sum of absolute values.
-/

namespace Sudoku
@[expose] public section
open Finset
variable {n : ℕ} {a b z : Fin n → ℂ} {δ κ : ℝ}

theorem norm_sum_fin_le {f : Fin n → ℂ} {r : ℝ} (h : ∀ i, ‖f i‖ ≤ r) :
    ‖∑ i, f i‖ ≤ n * r := by
  apply (norm_sum_le _ _).trans
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ (fun i ↦ ‖f i‖) r (fun i _ ↦ h i)

theorem weighted_lower (hd : δ ≤ 1 / 20) (ha : ∀ i, ‖a i - 1‖ ≤ δ)
    (hz : ∀ i, ‖z i - 1‖ ≤ 3 * δ) :
    79 / 100 * n ≤ ‖∑ i, a i * z i‖ := by
  have he (i : Fin n) : ‖a i * z i - 1‖ ≤ 21 / 100 := by
    have hzi : ‖z i‖ ≤ 23 / 20 := by
      have h := norm_le_norm_sub_add (z i) 1
      rw [norm_one] at h
      linarith [hz i]
    rw [show a i * z i - 1 = (a i - 1) * z i + (z i - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul ((ha i).trans hd) hzi (norm_nonneg _) (by norm_num), hz i]
  have h := norm_sum_fin_le he
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    norm_sub_rev] at h
  have hl := (norm_sub_norm_le _ _).trans h
  rw [Complex.norm_natCast] at hl
  linarith

theorem change_le (ha : ∀ i, ‖a i - 1‖ ≤ δ) (hb : ∀ i, ‖b i - 1‖ ≤ δ) (i : Fin n) :
    ‖b i - a i‖ ≤ 2 * δ := by
  rw [← sub_sub_sub_cancel_right (b i) (a i) 1, two_mul]
  exact norm_sub_le_of_le (hb i) (ha i)

theorem weighted_change (ha : ∀ i, ‖a i - 1‖ ≤ δ) (hb : ∀ i, ‖b i - 1‖ ≤ δ)
    (hz : ∀ i, ‖z i - 1‖ ≤ κ) :
    ‖(∑ i, b i * z i) - ∑ i, a i * z i‖ ≤
      ‖∑ i, (b i - a i)‖ + n * (2 * δ * κ) := by
  have he (i : Fin n) : ‖(b i - a i) * (z i - 1)‖ ≤ 2 * δ * κ := by
    rw [norm_mul]
    exact mul_le_mul (change_le ha hb i) (hz i) (norm_nonneg _)
      ((norm_nonneg _).trans (change_le ha hb i))
  have h := norm_sum_fin_le he
  simp only [mul_sub, mul_one, sub_mul, sum_sub_distrib] at h
  rw [sum_sub_distrib]
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left h _)

theorem weighted_ratio (hd0 : 0 ≤ δ) (hd : δ ≤ 1 / 20)
    (ha : ∀ i, ‖a i - 1‖ ≤ δ) (hb : ∀ i, ‖b i - 1‖ ≤ δ)
    (hz : ∀ i, ‖z i - 1‖ ≤ 3 * δ) (hn : 0 < n) :
    (∑ i, a i * z i) ≠ 0 ∧
      ‖(∑ i, b i * z i) / (∑ i, a i * z i) - 1‖ ≤ 3 * δ := by
  have hl := weighted_lower hd ha hz
  have hpos : 0 < ‖∑ i, a i * z i‖ :=
    lt_of_lt_of_le (by positivity) hl
  have hne := norm_pos_iff.mp hpos
  refine ⟨hne, ?_⟩
  rw [div_sub_one hne, norm_div, div_le_iff₀ hpos]
  apply (weighted_change ha hb hz).trans
  calc
    _ ≤ n * (2 * δ) + n * (2 * δ * (3 * δ)) :=
      add_le_add_left (norm_sum_fin_le (change_le ha hb)) _
    _ ≤ 3 * δ * (79 / 100 * n) := by
      have h := mul_le_mul_of_nonneg_left (show 2 * δ + 2 * δ * (3 * δ) ≤ 3 * δ * (79 / 100)
        by nlinarith) (Nat.cast_nonneg (α := ℝ) n)
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end
end Sudoku
