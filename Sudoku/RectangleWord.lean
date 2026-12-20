module

public import Sudoku.RectangleMaskedLog
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # All mixed derivatives of the ratio from three matching models -/

namespace Sudoku.Rect
@[expose] public section
open Mesh Finset Filter Topology
open scoped Classical
noncomputable section
variable {m k h n : ℕ} {J : Type}

def symbolLog (f : Placement m h) (s : Symbol m) (z : Array m k) :=
  Complex.log (shiftedFactor f s z)

def totalLog (f : Placement m h) (z : Array m k) := ∑ s, symbolLog f s z

def tableLog (h : ℕ) (z : Array m k) := Complex.log (shiftedTable h z)

theorem table_zero (hh : h < m) (hk : k < m) : shiftedTable h (0 : Array m k) = 1 := by
  rw [shiftedTable,add_zero,psi_one hh hk]

theorem symbolLog_analytic (hk : k < m) (f : Placement m h) (s : Symbol m) :
    AnalyticAt ℂ (symbolLog (k := k) f s) 0 :=
  (factor_analytic f s).clog (by simp [factor_zero hk])

theorem totalLog_analytic (hk : k < m) (f : Placement m h) :
    AnalyticAt ℂ (totalLog (k := k) f) 0 :=
  analyticAt_fun_sum _ fun s _ ↦ symbolLog_analytic hk f s

theorem tableLog_analytic (hh : h < m) (hk : k < m) :
    AnalyticAt ℂ (tableLog (m := m) (k := k) h) 0 :=
  (table_analytic h).clog (by simp [table_zero hh hk])

theorem log_germ (hh : h < m) (hk : k < m) (f : Placement m h) :
    (fun z : Array m k ↦ Complex.log (shifted f z)) =ᶠ[𝓝 0]
      fun z ↦ 1 * totalLog f z - tableLog h z := by
  let D := fun z : Array m k ↦ totalLog f z - tableLog h z
  have ha : AnalyticAt ℂ D 0 := (totalLog_analytic hk f).fun_sub (tableLog_analytic hh hk)
  have hd : D 0 = 0 := by simp [D,totalLog,symbolLog,tableLog,factor_zero hk,table_zero hh hk]
  have ht : ∀ᶠ z in 𝓝 0, ‖D z‖ < Real.pi :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (by simpa [hd] using Real.pi_pos))
  have hs : ∀ᶠ z : Array m k in 𝓝 0, ∀ s, shiftedFactor f s z ≠ 0 :=
    eventually_all.mpr fun s ↦ (factor_analytic f s).continuousAt.eventually_ne
      (by rw [factor_zero hk]; exact one_ne_zero)
  filter_upwards [ht,hs,(table_analytic h).continuousAt.eventually_ne
    (show shiftedTable h (0 : Array m k) ≠ 0 by rw [table_zero hh hk]; exact one_ne_zero)]
    with z hz hs hp
  have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hz)
  have he : Complex.exp (D z) = shifted f z := by
    rw [show D z = totalLog f z - tableLog h z from rfl,Complex.exp_sub,totalLog,
      Complex.exp_sum,tableLog,Complex.exp_log hp,shifted,ratio,generating_product]
    simp only [symbolLog,Complex.exp_log (hs _)]
    rfl
  rw [← he,Complex.log_exp hi.1 hi.2.le,one_mul]

theorem sum_wordJet [Fintype J] {I : Type} (S : Finset I) (F : I → (J → ℂ) → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (F i) 0) (w : List J) :
    wordJet (fun z ↦ ∑ i ∈ S, F i z) w = ∑ i ∈ S, wordJet (F i) w := by
  rw [wordJet_get (analyticAt_fun_sum _ fun i _ ↦ ha i)]
  simp_rw [wordJet_get (ha _) w]
  unfold mixedJet
  rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ (ha i).contDiffAt),_root_.sum_apply]

def differenceJet (h : ℕ) (w : List (Index m k)) :=
  ↑(m^2-m*h) * wordLog (symbolMatching m) w.length w +
    ↑(h*(m-(w.map Prod.snd).toFinset.card)) * wordLog (symbolMatching (m-1)) w.length w -
    wordLog (tableMatching h) w.length w

theorem difference_jet (hh : h < m) (hk : k < m) (f : Placement m h)
    (w : List (Index m k)) (hw : w.length < m) :
    wordJet (fun z ↦ Complex.log (shifted f z)) w = differenceJet h w := by
  have hv : w.length ≤ volume m h := hw.le.trans (Nat.le_mul_of_pos_right _
    (Nat.sub_pos_of_lt (hh.trans_le (Nat.le_self_pow (by decide) _))))
  have hs (s) : w.length ≤ size f s := by rw [size,allowed_card]; split <;> omega
  have ht : wordJet (tableLog h) w = wordLog (tableMatching h) w.length w :=
    word_log_eq (table_analytic h) (table_zero hh hk)
      (fun u hu ↦ table_jet hh hk u (hu.trans hv)) w le_rfl
  rw [wordJet_congr (log_germ hh hk f),wordJet_linear (totalLog_analytic hk f)
    (tableLog_analytic hh hk),ht,one_mul]
  unfold totalLog
  rw [sum_wordJet _ _ (symbolLog_analytic hk f)]
  unfold symbolLog
  simp_rw [log_factor_jet hk f _ w (hs _)]
  rw [sum_masks f w (fun a ↦ wordLog (symbolMatching a) w.length w)]
  rfl

def wordExp (A : List J → ℂ) : ℕ → List J → ℂ
  | _, [] => 1
  | 0, _ :: _ => 0
  | r+1, e :: w => splitWords w (fun u v ↦ wordExp A r u * A (e :: v))

theorem word_exp_eq [Fintype J] {F : (J → ℂ) → ℂ} (ha : AnalyticAt ℂ F 0) (hf : F 0 = 1)
    {A : List J → ℂ} (hA : ∀ w, w.length ≤ n → wordJet (fun z ↦ Complex.log (F z)) w = A w)
    (w : List J) (hw : w.length ≤ n) : wordJet F w = wordExp A n w := by
  induction n generalizing w with
  | zero =>
    obtain rfl : w = [] := by simpa using hw
    exact hf
  | succ n ih =>
    cases w with
    | nil => exact hf
    | cons e w =>
      rw [word_log_step ha hf,wordExp]
      apply splitWords_congr
      intro u v huv
      simp only [List.length_cons] at hw
      rw [ih (fun t ht ↦ hA t (by omega)) u (by omega),hA _ (by simp; omega)]

def ratioJet (h : ℕ) (w : List (Index m k)) := wordExp (differenceJet h) w.length w

theorem ratio_jet (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (f : Placement m h)
    (hn : n < m) (t : Fin n → Index m k) :
    mixedJet (shifted f) t = ratioJet h (List.ofFn t).reverse := by
  have ha := shifted_analytic hm hh hk f
  rw [← wordJet_tuple ha,ratioJet,List.length_reverse,List.length_ofFn]
  exact word_exp_eq ha (by rw [shifted,add_zero,ratio_unit hh hk])
    (fun w hw ↦ difference_jet hh hk f w (hw.trans_lt hn)) _ (by simp)

end
end
end Sudoku.Rect
