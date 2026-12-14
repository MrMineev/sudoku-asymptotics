module

public import Sudoku.WordJets
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # A finite moment-cumulant recursion for arbitrary mixed logarithmic derivatives -/

namespace Sudoku.Mesh
@[expose] public section
open Filter Topology
open scoped Classical
noncomputable section
variable {J : Type}

theorem splitWords_congr {F G : List J → List J → ℂ} (w : List J)
    (he : ∀ u v, u.length + v.length = w.length → F u v = G u v) :
    splitWords w F = splitWords w G := by
  induction w generalizing F G with
  | nil => exact he [] [] rfl
  | cons e w ih =>
    rw [splitWords,splitWords]
    congr 1
    · apply ih
      intro u v h
      exact he _ _ (by simp only [List.length_cons]; omega)
    · apply ih
      intro u v h
      exact he _ _ (by simp only [List.length_cons]; omega)

theorem splitWords_empty (w : List J) (F : List J → List J → ℂ) :
    splitWords w F = F [] w +
      splitWords w (fun u v ↦ if u.isEmpty then 0 else F u v) := by
  induction w generalizing F with
  | nil => simp [splitWords]
  | cons e w ih =>
    rw [splitWords,splitWords,ih (fun u v ↦ F u (e :: v))]
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
    rw [add_left_comm]

def wordLog (A : List J → ℂ) : ℕ → List J → ℂ
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, e :: w => A (e :: w) - splitWords w (fun u v ↦
      if u.isEmpty then 0 else A u * wordLog A k (e :: v))

variable [Fintype J] {f : (J → ℂ) → ℂ}

theorem word_log_step (ha : AnalyticAt ℂ f 0) (h : f 0 = 1) (e : J) (w : List J) :
    wordJet f (e :: w) = splitWords w (fun u v ↦
      wordJet f u * wordJet (fun z ↦ Complex.log (f z)) (e :: v)) := by
  let g := fun z ↦ Complex.log (f z)
  have hs : f 0 ∈ Complex.slitPlane := by simp [h]
  have hg : AnalyticAt ℂ g 0 := ha.clog hs
  have he : coordD e f =ᶠ[𝓝 0] f * coordD e g := by
    filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hs)] with z hz hsz
    rw [Pi.mul_apply,coordD,coordD,show fderiv ℂ g z = _ from
      (hz.differentiableAt.hasFDerivAt.clog hsz).fderiv,_root_.smul_apply,smul_eq_mul,
      mul_inv_cancel_left₀ (Complex.slitPlane_ne_zero hsz)]
  rw [wordJet,wordJet_congr he,wordJet_mul ha (coordD_analytic hg e)]
  rfl

theorem word_log_eq (ha : AnalyticAt ℂ f 0) (h : f 0 = 1) {A : List J → ℂ}
    {k : ℕ} (hA : ∀ u, u.length ≤ k → wordJet f u = A u) (w : List J) (hw : w.length ≤ k) :
    wordJet (fun z ↦ Complex.log (f z)) w = wordLog A k w := by
  induction k generalizing w with
  | zero =>
    have he : w = [] := by simpa using hw
    simp [he,wordJet,h,wordLog]
  | succ k ih =>
    cases w with
    | nil => simp [wordJet,h,wordLog]
    | cons e w =>
      have he := word_log_step ha h e w
      rw [splitWords_empty,show wordJet f [] = 1 from h,one_mul,hA _ hw] at he
      rw [wordLog,he,add_sub_assoc]
      simp only [List.length_cons] at hw
      have heq : ∀ u v : List J, u.length + v.length = w.length →
          (if u.isEmpty then (0:ℂ) else
            wordJet f u * wordJet (fun z ↦ Complex.log (f z)) (e :: v)) =
          (if u.isEmpty then 0 else A u * wordLog A k (e :: v)) := by
        intro u v huv
        split
        · rfl
        next hu =>
          have hp : 0 < u.length := by cases u <;> simp at hu ⊢
          rw [hA u (by omega),ih (fun a ha ↦ hA a (by omega)) _ (by simp; omega)]
      rw [splitWords_congr w heq]
      simp

end
end
end Sudoku.Mesh
