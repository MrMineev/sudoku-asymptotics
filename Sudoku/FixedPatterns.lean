module

public import Sudoku.WordRelabel
import Mathlib.Tactic.Ring

/-! # Exact reduction to a fixed three-by-three grid

Each equality pattern occurs with multiplicity `(m)_rows (m)_cols`. Average
over its representatives in the small grid to avoid choosing canonical labels.
-/

namespace Sudoku.Mesh
@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {k m n : ℕ}

theorem patternCount_ne {t : Fin n → Cell m} (ht : repeated t) (hn : n ≤ 6) :
    patternCount 3 t ≠ 0 := by
  have h (a : Cell m → Fin m) : (labelSet (a ∘ t)).card ≤ 3 := by
    rw [labelSet,← image_image]
    exact card_image_le.trans (three_cells hn t ht)
  exact mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (h Prod.fst)).ne')
    (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (h Prod.snd)).ne')

theorem patternCount_same {t : Fin n → Cell k} {s : Fin n → Cell m}
    (h : samePattern t s) (d : ℕ) : patternCount d t = patternCount d s := by
  rw [patternCount,patternCount,h.1.size,h.2.size]

theorem pattern_symm {t : Fin n → Cell k} {s : Fin n → Cell m} :
    samePattern t s ↔ samePattern s t := by
  exact ⟨fun h ↦ ⟨fun i j ↦ (h.1 i j).symm,fun i j ↦ (h.2 i j).symm⟩,
    fun h ↦ ⟨fun i j ↦ (h.1 i j).symm,fun i j ↦ (h.2 i j).symm⟩⟩

def patternSum (m r n : ℕ) :=
  ∑ t : Fin n → Cell 3 with repeated t,
    patternCount m t * (wordTerm m r t / patternCount 3 t)

private theorem spread_term (s : Fin n → Cell m) (r : ℕ) (hn : n ≤ 6) :
    wordTerm m r s = ∑ t : Fin n → Cell 3,
      (if samePattern s t then (1:ℂ) else 0) * (wordTerm m r s / patternCount 3 s) := by
  rw [← sum_mul,pattern_count]
  by_cases h : repeated s
  · rw [mul_div_cancel₀ _ (patternCount_ne h hn)]
  rw [wordTerm_singleton m r h,zero_div,mul_zero]

theorem wordSum_fixed (hm : 3 ≤ m) (r : ℕ) (hn : n ≤ 6) :
    wordSum m r n = patternSum m r n := by
  rw [wordSum_all,patternSum]
  calc
    _ = ∑ s : Fin n → Cell m, ∑ t : Fin n → Cell 3,
        (if samePattern s t then (1:ℂ) else 0) * (wordTerm m r s / patternCount 3 s) :=
      sum_congr rfl fun s _ ↦ spread_term s r hn
    _ = ∑ t : Fin n → Cell 3, patternCount m t * (wordTerm m r t / patternCount 3 t) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← pattern_count,sum_mul]
      apply sum_congr rfl
      intro s _
      by_cases h : samePattern t s
      · rw [ite_eq_left (pattern_symm.mp h),ite_eq_left h,wordTerm_same hm h,
          patternCount_same h 3]
      rw [ite_eq_right (mt pattern_symm.mp h),ite_eq_right h,zero_mul,zero_mul]
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro t ht h
      have hh : ¬ repeated t := fun hr ↦ h (mem_filter.mpr ⟨ht,hr⟩)
      rw [wordTerm_singleton m r hh,zero_div,mul_zero]

def patternCoeff (m n : ℕ) :=
  jetCumulants (patternSum m 0) (patternSum m 1) (patternSum m 2) n / n.factorial

theorem wordCoeff_fixed (hm : 3 ≤ m) (hn : n ≤ 6) : wordCoeff m n = patternCoeff m n := by
  have he (r : ℕ) (i : ℕ) (hi : i ≤ n) := wordSum_fixed hm r (hi.trans hn)
  have hh (i : ℕ) (hi : i ≤ n) :
      jetProduct (wordSum m 0) (wordSum m 0) i =
      jetProduct (patternSum m 0) (patternSum m 0) i :=
    jetProduct_congr (fun j hj ↦ he 0 j (hj.trans hi)) (fun j hj ↦ he 0 j (hj.trans hi))
  unfold wordCoeff patternCoeff jetCumulants
  rw [he 0 n le_rfl,he 1 n le_rfl,he 2 n le_rfl,hh n le_rfl,
    jetProduct_congr (he 0) (he 1),jetProduct_congr hh (he 0)]

def PatternEstimate : Prop :=
  Tendsto (fun m : ℕ ↦ (m:ℂ) *
    (patternCoeff m 4 + patternCoeff m 5 + patternCoeff m 6 - 1/4)) atTop (𝓝 (25/12))

theorem word_iff_pattern : WordEstimate ↔ PatternEstimate := by
  unfold WordEstimate PatternEstimate
  apply tendsto_congr'
  filter_upwards [eventually_ge_atTop 3] with m hm
  rw [wordCoeff_fixed hm (by decide : 4 ≤ 6),wordCoeff_fixed hm (by decide : 5 ≤ 6),
    wordCoeff_fixed hm le_rfl]

theorem statement_of_pattern (hc : PatternEstimate) (hg : GraphEstimate) :
    SudokuTarget.Statement := statement_of_word (word_iff_pattern.mpr hc) hg

end
end
end Sudoku.Mesh
