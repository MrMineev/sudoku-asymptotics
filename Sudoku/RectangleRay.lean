module

public import Sudoku.RectangleLogJet
import Mathlib.Tactic.Ring

/-! # Rays of the comparison ratio with variable product weights -/

namespace Sudoku.Rect
@[expose] public section
open Mesh AnalyticWeights Finset
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ}

def shifted (f : Placement m h) (z : Array m k) := ratio f (1+z)

def rayOffset (ζ : ℂ) (t : Index m k → Fin q) := phase ζ t - 1

def rayMean (f : Placement m h) (ζ : ℂ) (p : Index m k → Fin q → ℂ) (a : ℂ) :=
  productMean p (fun t ↦ shifted f (a • rayOffset ζ t))

theorem shifted_analytic (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (f : Placement m h) :
    AnalyticAt ℂ (shifted (k := k) f) 0 := by
  have hn : psi h (1+(0 : Array m k)) ≠ 0 := by
    rw [add_zero]
    exact (near_nonzero hm hh hk (by intro e; simp) f).2
  have he (e : Index m k) : AnalyticAt ℂ (fun z : Array m k ↦ (1+z) e) 0 :=
    analyticAt_const.fun_add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) e).analyticAt 0)
  have hu (t : Index m k → ℕ) : AnalyticAt ℂ (fun z : Array m k ↦ monomial (1+z) t) 0 :=
    analyticAt_fun_prod _ fun e _ ↦ (he e).fun_pow _
  unfold shifted ratio generating psi tablePoly
  refine AnalyticAt.fun_div ?_ ?_ hn
  · simp_rw [div_eq_mul_inv]
    exact (analyticAt_fun_sum _ fun _ _ ↦ hu _).fun_mul analyticAt_const
  exact analyticAt_const.fun_mul (analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.fun_mul (hu _))

theorem rayMean_analytic (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (f : Placement m h) (ζ : ℂ) (p : Index m k → Fin q → ℂ) :
    AnalyticAt ℂ (rayMean f ζ p) 0 := by
  unfold rayMean productMean
  apply analyticAt_fun_sum
  intro t _
  have ha : AnalyticAt ℂ (shifted f) ((0:ℂ) • rayOffset ζ t) := by
    rw [zero_smul]; exact shifted_analytic hm hh hk f
  exact analyticAt_const.fun_mul (ha.comp (f := fun a : ℂ ↦ a • rayOffset ζ t)
    (analyticAt_id.fun_smul analyticAt_const))

theorem rayMean_zero (hh : h < m) (hk : k < m) (f : Placement m h) (ζ : ℂ)
    {p : Index m k → Fin q → ℂ} (hp : ∀ e, ∑ i, p e i = 1) : rayMean f ζ p 0 = 1 := by
  simp only [rayMean,productMean,shifted,zero_smul,add_zero,ratio_unit hh hk,mul_one]
  rw [← Fintype.prod_sum]
  simp [hp]

theorem rayMean_joint (f : Placement m h) (ζ : ℂ) (p d : Fin q → ℂ) :
    rayMean f ζ (combine (k := k) (fun _ ↦ d) (fun _ ↦ p)) =
      joint k f (meshPoint ζ) p d := by
  funext a
  let G := fun z : Array m k ↦ shifted f (a • (z-1))
  have he (v : Fin m → ℂ) (y : Ordinary m k → ℂ) :
      G (combine v y) = ordinary f a (expandRow a v) y := by
    unfold G shifted ordinary
    congr 1
    funext e
    rcases e with ⟨_|i,j⟩ <;> rfl
  change productMean _ (fun t ↦ G (meshPoint ζ ∘ t)) = _
  rw [split_product]
  simp only [nested,he,joint]
  rfl

theorem rayMean_jet_diff (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (f : Placement m h) (ζ : ℂ) {p : ℂ → Index m k → Fin q → ℂ}
    (hp : ∀ e i, Differentiable ℂ (fun t ↦ p t e i)) (n : ℕ) :
    Differentiable ℂ (fun t ↦ jet (rayMean f ζ (p t)) n) := by
  have hd (v : Index m k → Fin q) :=
    ray_smooth (shifted_analytic hm hh hk f) (rayOffset ζ v) n
  have he (t : ℂ) : jet (rayMean f ζ (p t)) n =
      ∑ v, (∏ e, p t e (v e)) * iteratedDeriv n
        (fun a : ℂ ↦ shifted f (a • rayOffset ζ v)) 0 := by
    unfold jet rayMean productMean
    rw [iteratedDeriv_fun_sum (fun v _ ↦ contDiffAt_const.mul (hd v))]
    simp_rw [iteratedDeriv_const_mul _ (hd _)]
  simp_rw [he]
  apply Differentiable.fun_sum
  intro v _
  exact (Differentiable.fun_finsetProd (fun e _ ↦ hp e (v e))).mul_const _

end
end
end Sudoku.Rect
