module

public import Sudoku.LastThree
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # A product rule for ordered words of coordinate derivatives

The final slot of `iteratedFDeriv` is differentiated first, so the list of
directions in evaluation order is the reverse of the original tuple.
-/

namespace Sudoku.Mesh
@[expose] public section
open Filter Topology
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {f g : (J → ℂ) → ℂ}

def coordD (e : J) (f : (J → ℂ) → ℂ) (z : J → ℂ) :=
  fderiv ℂ f z (Pi.single e 1)

def wordJet (f : (J → ℂ) → ℂ) : List J → ℂ
  | [] => f 0
  | e :: w => wordJet (coordD e f) w

theorem coordD_analytic (hf : AnalyticAt ℂ f 0) (e : J) :
    AnalyticAt ℂ (coordD e f) 0 := by
  let L := ContinuousLinearMap.apply ℂ ℂ (Pi.single e 1 : J → ℂ)
  exact (L.analyticAt _).comp hf.fderiv

theorem wordJet_tuple (hf : AnalyticAt ℂ f 0) {n : ℕ} (t : Fin n → J) :
    wordJet f (List.ofFn t).reverse = mixedJet f t := by
  induction n generalizing f with
  | zero => simp [mixedJet,iteratedFDeriv_zero_apply,wordJet]
  | succ n ih =>
    let e := t (Fin.last n)
    let L := ContinuousLinearMap.apply ℂ ℂ (Pi.single e 1 : J → ℂ)
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append,List.reverse_singleton,
      List.singleton_append,wordJet,ih (coordD_analytic hf e)]
    unfold mixedJet
    rw [iteratedFDeriv_succ_apply_right]
    change iteratedFDeriv ℂ n (L ∘ fderiv ℂ f) 0 _ = _
    rw [L.iteratedFDeriv_comp_left (hf.fderiv.contDiffAt (n := n)) le_rfl]
    rfl

theorem wordJet_get (hf : AnalyticAt ℂ f 0) (w : List J) :
    wordJet f w = mixedJet f w.reverse.get := by
  simpa only [List.ofFn_get,List.reverse_reverse] using wordJet_tuple hf w.reverse.get

omit [Fintype J] in
theorem wordJet_congr (he : f =ᶠ[𝓝 0] g) (w : List J) :
    wordJet f w = wordJet g w := by
  induction w generalizing f g with
  | nil => exact he.eq_of_nhds
  | cons e w ih =>
    rw [wordJet,wordJet]
    apply ih
    filter_upwards [he.fderiv (𝕜 := ℂ)] with z hz
    rw [coordD,coordD,hz]

theorem wordJet_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (w : List J) :
    wordJet (f + g) w = wordJet f w + wordJet g w := by
  rw [wordJet_get (hf.add hg),wordJet_get hf,wordJet_get hg]
  unfold mixedJet
  rw [iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt,_root_.add_apply]

theorem wordJet_linear (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (c : ℂ)
    (w : List J) :
    wordJet (fun z ↦ c * f z - g z) w = c * wordJet f w - wordJet g w := by
  have h : AnalyticAt ℂ (c • f) 0 := analyticAt_const.fun_mul hf
  change wordJet (c • f - g) w = _
  rw [wordJet_get (h.sub hg),wordJet_get hf,wordJet_get hg]
  unfold mixedJet
  rw [iteratedFDeriv_sub_apply h.contDiffAt hg.contDiffAt,
    iteratedFDeriv_const_smul_apply hf.contDiffAt,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]

def splitWords : List J → (List J → List J → ℂ) → ℂ
  | [], F => F [] []
  | e :: w, F => splitWords w (fun u v ↦ F (e :: u) v) +
      splitWords w (fun u v ↦ F u (e :: v))

theorem wordJet_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (w : List J) :
    wordJet (f * g) w = splitWords w (fun u v ↦ wordJet f u * wordJet g v) := by
  induction w generalizing f g with
  | nil => rfl
  | cons e w ih =>
    have he : coordD e (f * g) =ᶠ[𝓝 0] coordD e f * g + f * coordD e g := by
      filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with z hz hw
      rw [coordD,(hz.differentiableAt.hasFDerivAt.mul hw.differentiableAt.hasFDerivAt).fderiv]
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply,coordD]
      rw [add_comm,mul_comm (g z)]
    have ha := coordD_analytic hf e
    have hb := coordD_analytic hg e
    rw [wordJet,wordJet_congr he,wordJet_add (ha.mul hg) (hf.mul hb),ih ha hg,ih hf hb,
      splitWords]
    rfl

end
end
end Sudoku.Mesh
