module

public import Sudoku.SupportPatterns

/-! # A short sum for each jet through degree six -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {m n k : ℕ}

theorem cellReps_card :
    (cellReps 1).card = 1 ∧ (cellReps 2).card = 3 ∧ (cellReps 3).card = 15 := by
  decide +kernel

def shapeSum (m r n k : ℕ) :=
  ∑ z ∈ shapes k n, (n.factorial : ℂ) / orderFactor z *
    ∑ p ∈ cellReps k, patternCount m p * wordTerm m r (p ∘ z)

theorem supportSum_shape (hm : 6 ≤ m) (hn : n ∈ Icc 1 6) (hk : k ∈ Icc 1 3) (r : ℕ) :
    supportSum k (wordTerm (n := n) (k := m) m r) = shapeSum m r n k := by
  have he (q : Fin k → Cell m) := sum_shapes hk hn (fun z ↦ wordTerm m r (q ∘ z))
    (fun z σ ↦ wordTerm_perm (by omega) ((mem_Icc.mp hn).2.trans hm) r (q ∘ z) σ)
  unfold supportSum shapeSum
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum,sum_cellReps hk (by omega)]

def shortJet (m r n : ℕ) :=
  shapeSum m r n 1 + shapeSum m r n 2 / 2 + shapeSum m r n 3 / 6

theorem wordSum_short (hm : 6 ≤ m) (hn : n ≤ 6) (r : ℕ) :
    wordSum m r n = shortJet m r n := by
  by_cases h : n = 0
  · subst n
    have hz (r : ℕ) : wordPower (J := Fin m) m r [] = 0 := by
      cases r <;> simp [wordPower,splitWords,wordRatio,wordLog]
    simp [wordSum,shortJet,shapeSum,shapes,hz]
  have hn' : n ∈ Icc 1 6 := mem_Icc.mpr ⟨by omega,hn⟩
  change (∑ t : Fin n → Cell m with repeated t, wordTerm m r t) = _
  rw [three_supports hn',supportSum_shape hm hn' (by decide : 1 ∈ Icc 1 3),
    supportSum_shape hm hn' (by decide : 2 ∈ Icc 1 3),
    supportSum_shape hm hn' (by decide : 3 ∈ Icc 1 3),div_one]
  rfl

def shortCoeff (m n : ℕ) :=
  jetCumulants (shortJet m 0) (shortJet m 1) (shortJet m 2) n / n.factorial

theorem wordCoeff_short (hm : 6 ≤ m) (hn : n ≤ 6) : wordCoeff m n = shortCoeff m n := by
  have he (r : ℕ) (i : ℕ) (hi : i ≤ n) := wordSum_short hm (hi.trans hn) r
  have hh (i : ℕ) (hi : i ≤ n) :
      jetProduct (wordSum m 0) (wordSum m 0) i =
      jetProduct (shortJet m 0) (shortJet m 0) i :=
    jetProduct_congr (fun j hj ↦ he 0 j (hj.trans hi)) (fun j hj ↦ he 0 j (hj.trans hi))
  unfold wordCoeff shortCoeff jetCumulants
  rw [he 0 n le_rfl,he 1 n le_rfl,he 2 n le_rfl,hh n le_rfl,
    jetProduct_congr (he 0) (he 1),jetProduct_congr hh (he 0)]

def ShortEstimate : Prop :=
  Tendsto (fun m : ℕ ↦ (m:ℂ) *
    (shortCoeff m 4 + shortCoeff m 5 + shortCoeff m 6 - 1/4)) atTop (𝓝 (25/12))

theorem pattern_iff_short : PatternEstimate ↔ ShortEstimate := by
  unfold PatternEstimate ShortEstimate
  apply tendsto_congr'
  filter_upwards [eventually_ge_atTop 6] with m hm
  have he (i : ℕ) (hi : i ≤ 6) := (wordCoeff_fixed (by omega : 3 ≤ m) hi).symm.trans
    (wordCoeff_short hm hi)
  rw [he 4 (by decide),he 5 (by decide),he 6 le_rfl]

theorem statement_of_short (hc : ShortEstimate) (hg : GraphEstimate) :
    SudokuTarget.Statement := statement_of_pattern (pattern_iff_short.mpr hc) hg

end
end
end Sudoku.Mesh
