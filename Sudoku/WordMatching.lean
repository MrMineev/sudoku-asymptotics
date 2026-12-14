module

public import Sudoku.WordLog
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Data.Fintype.Fin

/-! # Evaluating log-power jets from the row and column counts of subwords -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {J : Type} [DecidableEq J] {m n : ℕ}

def countProduct (a : ℕ → ℂ) (w : List J) := ∏ j ∈ w.toFinset, a (w.count j)

theorem countProduct_tuple [Fintype J] {a : ℕ → ℂ} (ha : a 0 = 1) (t : Fin n → J) :
    countProduct a (List.ofFn t).reverse = ∏ j, a (multiplicityAt t j) := by
  rw [countProduct,prod_subset (subset_univ _)]
  · simp only [List.count_reverse,List.count_ofFn,multiplicityAt]
  intro j _ hj
  rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hj),ha]

def wordMatching (m d : ℕ) (w : List (J × J)) :=
  countProduct (fun r ↦ d.descFactorial r) (w.map Prod.fst) *
    countProduct (fun r ↦ d.descFactorial r) (w.map Prod.snd) /
      (↑((m*d).descFactorial w.length) : ℂ)

theorem wordMatching_tuple (d : ℕ) (t : Fin n → Cell m) :
    wordMatching m d (List.ofFn t).reverse = matchingJet d t := by
  have h : (fun r ↦ (d.descFactorial r : ℂ)) 0 = 1 := by simp
  simp only [wordMatching,List.map_reverse,List.map_ofFn,
    countProduct_tuple (a := fun r ↦ d.descFactorial r) h,
    List.length_reverse,List.length_ofFn,matchingJet,marginFactor,Fintype.card_fin]

theorem word_smallP (w : List (Cell m)) (hw : w.length ≤ m) :
    wordJet smallP w = wordMatching m 1 w := by
  have he := wordMatching_tuple 1 w.reverse.get
  rw [List.ofFn_get,List.reverse_reverse] at he
  rw [wordJet_get smallP_analytic,he]
  exact small_jet (by simpa using hw) _

theorem word_largeP (w : List (Cell m)) (hw : w.length ≤ m) :
    wordJet largeP w = wordMatching m (m^2) w := by
  have he := wordMatching_tuple (m^2) w.reverse.get
  rw [List.ofFn_get,List.reverse_reverse] at he
  rw [wordJet_get largeP_analytic,he]
  exact large_jet (by simpa using hw.trans (Nat.le_self_pow (by decide : 3 ≠ 0) m)) _

def wordRatio (m : ℕ) (w : List (J × J)) :=
  (m:ℂ)^2 * wordLog (wordMatching m 1) w.length w -
    wordLog (wordMatching m (m^2)) w.length w

theorem word_ratio (hm : 0 < m) (w : List (Cell m)) (hw : w.length ≤ m) :
    wordJet (logPower 1) w = wordRatio m w := by
  rw [wordJet_congr (log_split hm),wordJet_linear
    (smallP_analytic.clog (by simp)) (largeP_analytic.clog (by simp)),
    word_log_eq smallP_analytic smallP_zero (k := w.length)
      (fun u hu ↦ word_smallP u (hu.trans hw)) w le_rfl,
    word_log_eq largeP_analytic largeP_zero (k := w.length)
      (fun u hu ↦ word_largeP u (hu.trans hw)) w le_rfl]
  rfl

/-- Index `r` starts at zero for the first power of the log ratio. -/
def wordPower (m : ℕ) : ℕ → List (J × J) → ℂ
  | 0, w => wordRatio m w
  | r+1, w => splitWords w (fun u v ↦ wordPower m r u * wordRatio m v)

theorem word_power (hm : 0 < m) (r : ℕ) (w : List (Cell m)) (hw : w.length ≤ m) :
    wordJet (logPower (r+1)) w = wordPower m r w := by
  induction r generalizing w with
  | zero => exact word_ratio hm w hw
  | succ r ih =>
    have he : logPower (m := m) (r+2) = logPower (r+1) * logPower 1 := by
      funext z
      simp [logPower,pow_succ]
    rw [he,wordJet_mul (logPower_analytic hm _) (logPower_analytic hm _),wordPower]
    apply splitWords_congr
    intro u v huv
    rw [ih u (by omega),word_ratio hm v (by omega)]

theorem mixed_word (hm : 0 < m) (hn : n ≤ m) (r : ℕ) (t : Fin n → Cell m) :
    mixedJet (logPower (r+1)) t = wordPower m r (List.ofFn t).reverse := by
  rw [← wordJet_tuple (logPower_analytic hm _),word_power hm _ _ (by simpa using hn)]

end
end
end Sudoku.Mesh
