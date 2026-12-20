module

public import Sudoku.RectangleDummy
public import Sudoku.AverageLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The radial comparison average with two independent scalar laws -/

namespace Sudoku.Rect
@[expose] public section
open Finset Metric AnalyticWeights Mesh
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {x p d : Fin q → ℂ} {r s : ℝ} {a : ℂ}

def rowIntegrand (k : ℕ) (f : Placement m h) (x p : Fin q → ℂ) (a : ℂ) (v : Fin m → ℂ) :=
  ordinaryAvg k f a x p (expandRow a v)

def joint (k : ℕ) (f : Placement m h) (x p d : Fin q → ℂ) (a : ℂ) :=
  partialAvg x d univ (rowIntegrand k f x p a) 1

structure RadialDisc (m k : ℕ) (r s : ℝ) (a : ℂ) : Prop where
  ordinary : ‖a‖*(64*r) ≤ 1/10^8
  row : ‖a‖*(64*s) < 1/10^9
  cost : 2*10^18*((m-k:ℕ):ℝ)*(‖a‖*(64*s))^2 ≤ 1/64

theorem row_stable (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (hp : LocalLaw x p 1 r)
    (hs : 0 < s) (ha : RadialDisc m k r s a) (f : Placement m h) :
    AnalyticWeights.Stable 1 s (rowIntegrand k f x p a) :=
  (dummy_gradient hm hh hk hp ha.ordinary f).stable hs ha.row ha.cost

theorem joint_ne (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hp : LocalLaw x p 1 r) (hd : LocalLaw x d 1 s) (ha : RadialDisc m k r s a)
    (f : Placement m h) : joint k f x p d a ≠ 0 :=
  (hd.stable_partial (row_stable hm hh hk hp hd.pos ha f) univ).nz _ (one_inside hd.pos)

theorem expanded_one (a : ℂ) : expandRow a (1 : Fin m → ℂ) = 1 := by
  funext i; simp [expandRow]

theorem expanded_zero (v : Fin m → ℂ) : expandRow 0 v = 1 := by
  funext i; simp [expandRow]

theorem ordinary_zero (hh : h < m) (hk : k < m) (f : Placement m h)
    (z : Ordinary m k → ℂ) : ordinary f 0 1 z = 1 := by
  have he : slice 0 1 z = 1 := by
    funext e; rcases e with ⟨_|i,j⟩ <;> simp [slice]
  rw [ordinary,he,ratio_unit hh hk]

theorem radial_diff (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (ha : RadialDisc m k r s a) (f : Placement m h)
    {v : Fin m → ℂ} (hv : inside 1 s v) {z : Ordinary m k → ℂ} (hz : inside 1 r z) :
    DifferentiableAt ℂ (fun b ↦ ordinary f b (expandRow b v) z) a := by
  have hs : Small (expandRow a v) := by
    intro i
    rw [expandRow,add_sub_cancel_left,norm_mul]
    have ht : ‖v i-1‖ ≤ 64*s := by simpa [dist_eq_norm_sub] using (mem_ball.mp (hv i)).le
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans (by linarith [ha.row])
  let Z := fun b ↦ slice b (expandRow b v) z
  have he (e : Index m k) : AnalyticAt ℂ (fun b ↦ Z b e) a := by
    rcases e with ⟨_|i,j⟩ <;> simp only [Z,slice,expandRow] <;>
      exact analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)
  have hu (t : Index m k → ℕ) : AnalyticAt ℂ (fun b ↦ monomial (Z b) t) a :=
    analyticAt_fun_prod _ fun e _ ↦ (he e).fun_pow _
  have hn := near_nonzero hm hh hk (z := Z a)
    (fun e ↦ by unfold Z; linarith [slice_near ha.ordinary hs hz e]) f
  apply AnalyticAt.differentiableAt
  unfold ordinary ratio generating psi tablePoly
  refine AnalyticAt.fun_div ?_ ?_ hn.2
  · simp_rw [div_eq_mul_inv]
    exact (analyticAt_fun_sum _ fun _ _ ↦ hu _).fun_mul analyticAt_const
  exact analyticAt_const.fun_mul (analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.fun_mul (hu _))

theorem joint_log (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hp : LocalLaw x p 1 r) (hd : LocalLaw x d 1 s)
    {U : Set ℂ} (ha : ∀ a ∈ U, RadialDisc m k r s a) (f : Placement m h) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ ∀ a ∈ U, DifferentiableAt ℂ L a ∧
      ‖L a‖ ≤ (m:ℝ)^2 ∧ Complex.exp (L a) = joint k f x p d a := by
  have h₁ : Small (1 : Fin m → ℂ) := by intro i; simp
  obtain ⟨G,hG,hg⟩ := hp.average_log (f := fun b ↦ ordinary (k := k) f b 1)
    (fun a hu ↦ ordinary_stable hm hh hk (ha a hu).ordinary h₁ f)
    (fun a hu z hz ↦ by
      simpa only [expanded_one] using
        radial_diff hm hh hk (ha a hu) f (one_inside (J := Fin m) hd.pos) hz)
    (ordinary_zero hh hk f) univ
  obtain ⟨D,hD,hj⟩ := hd.average_log (f := rowIntegrand k f x p)
    (fun a hu ↦ row_stable hm hh hk hp hd.pos (ha a hu) f)
    (fun a hu v hv ↦ hp.partial_diff
      (f := fun b ↦ ordinary (k := k) f b (expandRow b v))
      (fun _ hz ↦ radial_diff hm hh hk (ha a hu) f hv hz) univ)
    (fun v ↦ by rw [rowIntegrand,expanded_zero]; exact hp.partial_one (ordinary_zero hh hk f) _) univ
  refine ⟨fun a ↦ D a + G a,by simp [hG,hD],?_⟩
  intro a hu
  obtain ⟨hg₁,hg₂,hg₃⟩ := hg a hu
  obtain ⟨hd₁,hd₂,hd₃⟩ := hj a hu
  refine ⟨hd₁.add hg₁,(norm_add_le _ _).trans ((add_le_add hd₂ hg₂).trans ?_),?_⟩
  · simp only [card_univ,Ordinary,Fintype.card_prod,Fintype.card_fin, Nat.cast_mul]
    have hkm : (k:ℝ) + 1 ≤ m := by exact_mod_cast hk
    nlinarith
  have he : slice a (1 : Fin m → ℂ) (1 : Ordinary m k → ℂ) = 1 := by
    funext e; rcases e with ⟨_|i,j⟩ <;> simp [slice]
  rw [ordinary,he,ratio_unit hh hk,mul_one] at hg₃
  rw [rowIntegrand,expanded_one] at hd₃
  rw [Complex.exp_add,hg₃]
  exact hd₃

end
end
end Sudoku.Rect
