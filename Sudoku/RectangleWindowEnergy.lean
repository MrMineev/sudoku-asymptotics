module

public import Sudoku.RectangleWindowSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The normalized stack vector in the intermediate window -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Filter Network Network.Letters
open scoped Classical
noncomputable section
variable {m k h : ℕ} {z : Array m k} {f : Placement m h} {c : Centre m k}

theorem flat_budget (hm : 0 < m) (hk : k ≤ m)
    (hv : deviation (unfoldRows (Fin.castLEEmb hk) z) ≤ 10^6) (j : ℕ) :
    (j:ℝ) + ∑ y, (award hk z j y)^2 ≤ flatBudget j := by
  by_cases hj : j ≤ 2
  · simp only [award,ite_eq_left hj,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,div_pow,one_pow,sq_sqrt (Nat.cast_nonneg m),
      mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    unfold flatBudget
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have ht := weight_squares hm (by norm_num : (0:ℝ) < 1024) 1
    (unfoldRows (Fin.castLEEmb hk) z) j
  simp only [award,ite_eq_right hj,manyWeight,flatBudget]
  unfold letterBudget at ht
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem flat_energy (hm : 0 < m) (hk : k ≤ m)
    (hv : deviation (unfoldRows (Fin.castLEEmb hk) z) ≤ 10^6)
    (hc : ∀ d, CoefficientControl hk d f z c) (p : Marks m k) :
    massSq (vector f z c) p ≤ flatWeight (pad hk p) := by
  by_cases hr : ∀ i, (pad hk p i).card ≠ 1
  · let d : Fin m := ⟨0,hm⟩
    apply (padded_contraction hk d (vector f z c) p (coefficient f z c p) (fun _ ↦ rfl)
      (awards hk z (pad hk p)) (fun _ ↦ award_nn hk z _)
      (fun s ↦ flatBudget (Network.active (pad hk p) s).card)
      (fun _ ↦ flat_budget hm hk hv _) _ (hc d p)).trans_eq
    rw [← pad_total hk p]
    have hp : slotPrice m = (scaleCost / m)^2 * (m * exp 1) := by
      unfold slotPrice; field_simp
    simp only [allScale,flatWeight,Masking.weight,hp,Masking.rows,hr,ite_false,flatColumn,
      prod_mul_distrib,mul_pow,pow_right_comm (scaleCost / m)]
    rw [← rebate_prod,prod_pow]
    ring
  push Not at hr
  obtain ⟨i,hi⟩ := hr
  rw [vector_zero hk p i hi]
  exact mul_nonneg (by unfold slotPrice; positivity) (mul_nonneg
    (prod_nonneg fun _ _ ↦ Masking.rows_nn _ _) (prod_nonneg fun _ _ ↦ flat_nn _ _))

theorem vector_gauge (hk : k < m) (f : Placement m h) (a : Line m k → ℂ)
    (ha : ∀ l, a l ≠ 0) (z : Array m k) (c : Centre m k) :
    vector f (gauge a z) c = vector f z c := by
  have he (g : Placement m h) (p : Marks m k) (y : Labels m k) :
      localRatio g (gauge a z) (insertions (fun _ ↦ false) y c p y) =
        localRatio g z (insertions (fun _ ↦ false) y c p y) := by
    obtain ⟨b,_⟩ := generating_permanents hk g z
    exact prod_congr rfl fun s _ ↦ mark_gauge (b s) a ha z c p y
  funext p x
  simp only [vector,coefficient,he]

theorem window_energy : ∀ᶠ m : ℕ in atTop, ∀ k (hk : k < m) h (f : Placement m h)
    (z : Array m k), deviation (unfoldRows (Fin.castLEEmb hk.le) z) ≤ 10^6 →
    (∀ e, ‖z e‖ = 1) → LineBound (unfoldRows (slotMap hk.le) z - 1) (1/100000) →
    ∃ c, size (window m k) (vector f z c) ≤ exp (-(smallLimit m:ℝ)) := by
  filter_upwards [window_sum,eventually_ge_atTop 2] with m hs hm k hk h f z hv hz hl
  obtain ⟨a,ha,hu,hc⟩ := scale_array hk (by norm_num) le_rfl _ hl (L := 2)
    (fun e ↦ (norm_sub_le _ _).trans (by rw [hz,norm_one]; norm_num))
  let c := common (gauge a z)
  have hC (d) : CoefficientControl hk.le d f z c := fun p u ↦
    all_coefficient hm hk d ha hu hc (by norm_num) (by norm_num) f p u
  refine ⟨c,le_of_sq_le_sq ?_ (exp_pos _).le⟩
  rw [size_sq]
  exact (sum_le_sum fun p _ ↦ flat_energy (by omega) hk.le hv hC p).trans (hs k hk.le)

end
end
end Sudoku.Rect.Stack
