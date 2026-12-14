module

public import Sudoku.WordMatching
import Mathlib.Tactic.Linarith

/-! # A coefficient target involving only finite counts and arithmetic -/

namespace Sudoku.Mesh
@[expose] public section
open Filter Topology Finset
open scoped Classical
noncomputable section
variable {m n : ℕ}

def exactMoment (m : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | k+2 => -((k:ℂ)+1) * (exactMoment m (k+1) + exactMoment m k) / (m:ℂ)

theorem exactMoment_eq (hm : 2 ≤ m) (hn : n ≤ m) : exactMoment m n = cellMoment m n := by
  have hp : 0 < m := by omega
  induction n using Nat.twoStepInduction with
  | zero => exact (cellMoment_zero hm).symm
  | one => exact (cellMoment_one hm).symm
  | more k ih ik =>
    have hq : m^2 + k + 2 < m^4 := by nlinarith [show 4 ≤ m^2 by nlinarith]
    rw [exactMoment,ik (by omega),ih (by omega),div_eq_iff
      (Nat.cast_ne_zero.mpr hp.ne' : (m:ℂ) ≠ 0),mul_comm (cellMoment m _)]
    exact (moment_step hp (Complex.isPrimitiveRoot_exp (m^4) (by positivity)) hq).symm

theorem tuple_exact (hm : 2 ≤ m) (hn : n ≤ m) (t : Fin n → Cell m) :
    tupleWeight t = countProduct (exactMoment m) (List.ofFn t).reverse := by
  rw [countProduct_tuple (a := exactMoment m) rfl,tupleWeight]
  apply prod_congr rfl
  intro e _
  symm
  apply exactMoment_eq hm
  exact le_trans (card_le_univ _) (by simpa using hn)

def wordSum (m r n : ℕ) :=
  ∑ t : Fin n → Cell m with repeated t,
    let w := (List.ofFn t).reverse
    countProduct (exactMoment m) w * wordPower m r w

theorem sparseJet_word (hm : 2 ≤ m) (hn : n ≤ m) (r : ℕ) :
    sparseJet m (r+1) n = wordSum m r n := by
  unfold sparseJet wordSum
  exact sum_congr rfl fun t _ ↦ congrArg₂ (· * ·) (tuple_exact hm hn t)
    (mixed_word (by omega) hn r t)

def wordCoeff (m n : ℕ) :=
  jetCumulants (wordSum m 0) (wordSum m 1) (wordSum m 2) n / n.factorial

theorem jetProduct_congr {a b c d : ℕ → ℂ} (ha : ∀ i ≤ n, a i = b i)
    (hc : ∀ i ≤ n, c i = d i) : jetProduct a c n = jetProduct b d n := by
  apply sum_congr rfl
  intro i hi
  rw [ha i (Nat.le_of_lt_succ (mem_range.mp hi)),hc _ (Nat.sub_le _ _)]

theorem sparseCoeff_word (hm : 2 ≤ m) (hn : n ≤ m) : sparseCoeff m n = wordCoeff m n := by
  have he (r : ℕ) (k : ℕ) (hk : k ≤ n) := sparseJet_word hm (hk.trans hn) r
  have hh (k : ℕ) (hk : k ≤ n) :
      jetProduct (sparseJet m 1) (sparseJet m 1) k =
      jetProduct (wordSum m 0) (wordSum m 0) k :=
    jetProduct_congr (fun i hi ↦ he 0 i (hi.trans hk)) (fun i hi ↦ he 0 i (hi.trans hk))
  unfold sparseCoeff wordCoeff jetCumulants
  rw [he 0 n le_rfl,he 1 n le_rfl,he 2 n le_rfl,hh n le_rfl,
    jetProduct_congr (he 0) (he 1),jetProduct_congr hh (he 0)]

def WordEstimate : Prop :=
  Tendsto (fun m : ℕ ↦ (m:ℂ) *
    (wordCoeff m 4 + wordCoeff m 5 + wordCoeff m 6 - 1/4)) atTop (𝓝 (25/12))

theorem last_three_iff_word : LastThreeEstimate ↔ WordEstimate := by
  unfold LastThreeEstimate WordEstimate
  apply tendsto_congr'
  filter_upwards [eventually_ge_atTop 6] with m hm
  have hp : 2 ≤ m := by omega
  rw [sparseCoeff_word hp (show 4 ≤ m by omega),sparseCoeff_word hp (show 5 ≤ m by omega),
    sparseCoeff_word hp hm]

theorem statement_of_word (hc : WordEstimate) (hg : GraphEstimate) :
    SudokuTarget.Statement := statement_of_last_three (last_three_iff_word.mpr hc) hg

end
end
end Sudoku.Mesh
