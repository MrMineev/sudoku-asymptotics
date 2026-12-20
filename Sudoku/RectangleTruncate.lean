module

public import Sudoku.NearLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Truncating a mesh law at the scale of a repeated row -/

namespace Sudoku.Rect
@[expose] public section
open Finset Real Mesh AnalyticWeights
noncomputable section
variable {m μ q : ℕ} {ζ : ℂ} {s : ℝ}

def trimWeight (ζ : ℂ) (μ : ℕ) (s : ℝ) (i : Fin q) :=
  if s ≤ ‖meshPoint ζ i - 1‖ then 0 else cellWeight ζ μ i

def trimMass (ζ : ℂ) (q μ : ℕ) (s : ℝ) := ∑ i : Fin q, trimWeight ζ μ s i

def trimLaw (ζ : ℂ) (μ : ℕ) (s : ℝ) (i : Fin q) :=
  trimWeight ζ μ s i / trimMass ζ q μ s

def trimCost (m : ℕ) := exp (-(growth m)^2 / 8)

theorem trim_variation [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 10 ≤ m)
    (hn : m ≤ μ) (hu : μ ≤ m^2) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hs : 0 < s) (hc : growth m ^ 2 ≤ 2*μ*s^2) :
    ∑ i : Fin q, ‖cellWeight ζ μ i - trimWeight ζ μ s i‖ ≤ trimCost m := by
  have hq := NeZero.pos q
  have hm' : 0 < m := by omega
  have hμ : 0 < μ := by omega
  have hb : log μ ≤ 2 * log m := by
    simpa only [Nat.cast_pow,log_pow,Nat.cast_ofNat] using
      log_le_log (by positivity : 0 < (μ:ℝ)) (Nat.cast_le.mpr hu)
  have he (i : Fin q) : ‖cellWeight ζ μ i - trimWeight ζ μ s i‖ ≤ trimCost m / q := by
    rw [trimWeight]
    split
    · next hi =>
      rw [sub_zero,cellWeight,norm_div,Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hv : ‖meshPoint ζ i‖ = 1 := by simp [meshPoint,hz.norm'_eq_one (NeZero.ne q)]
      apply (poisson_decay (by omega : 10 ≤ μ) hv).trans
      have ht := pow_le_pow_left₀ hs.le hi 2
      rw [Scaling.phase_sq hv] at ht
      have ha : exp (1 / μ) / Mesh.mass μ ≤ exp (1 / μ) * (3 * μ) := by
        rw [div_le_iff₀ (mass_pos hμ),mul_assoc]
        exact le_mul_of_one_le_right (exp_pos _).le (mass_lower hμ)
      apply (mul_le_mul_of_nonneg_right ha (by unfold kernel; positivity)).trans
      rw [show 3 * (μ : ℝ) = exp (log 3 + log μ) by
        rw [exp_add,exp_log (by norm_num),exp_log (by positivity)],kernel,trimCost,
        ← exp_add,← exp_add,exp_le_exp]
      have hi' := one_div_le_one_div_of_le (by norm_num) (show (1:ℝ) ≤ μ by exact_mod_cast hμ)
      nlinarith only [hg,hl,hb,hc,hi',log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
        mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) μ)]
    rw [sub_self,norm_zero]
    unfold trimCost
    positivity
  apply (sum_le_sum fun i _ ↦ he i).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem trim_mass [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 10 ≤ m)
    (hn : m ≤ μ) (hu : μ ≤ m^2) (hq : μ^2 < q)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hs : 0 < s) (hc : growth m ^ 2 ≤ 2*μ*s^2) :
    ‖1 - trimMass ζ q μ s‖ ≤ trimCost m := by
  have ht : ∑ i : Fin q, cellWeight ζ μ i = 1 := by
    simpa [cellWeight,meshPoint,← sum_div,moment,cellAverage] using
      moment_zero (by omega) hz hq
  rw [← ht,trimMass,← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (trim_variation hz hm hn hu hg hl hs hc)

theorem trim_law [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hn : m ≤ μ) (hu : μ ≤ m^2) (hq : μ^2 < q)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hs : 0 < s) (hc : growth m ^ 2 ≤ 2*μ*s^2) :
    LocalLaw (meshPoint (q := q) ζ) (trimLaw ζ μ s) 1 s := by
  have hb : 1/2 ≤ ‖trimMass ζ q μ s‖ := by
    have he : trimCost m ≤ 1/2 := by
      rw [trimCost,neg_div,exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [add_one_le_exp (growth m^2/8)])
    have ht := norm_le_norm_sub_add 1 (trimMass ζ q μ s)
    rw [norm_one] at ht
    linarith [trim_mass hz (by omega) hn hu hq hg hl hs hc]
  have hp : 0 < ‖trimMass ζ q μ s‖ := by linarith
  refine ⟨hs,?_,?_,?_⟩
  · intro i hi
    rw [dist_eq_norm_sub]
    exact le_of_not_ge fun he ↦ hi (by simp [trimLaw,trimWeight,he])
  · unfold trimLaw
    rw [← sum_div]
    exact div_self (norm_pos_iff.mp hp)
  simp only [trimLaw,norm_div,← sum_div]
  rw [div_le_iff₀ hp]
  have ht := cell_variation hz (hm.trans hn) (show 4*μ < q by nlinarith)
  apply le_trans _ (ht.trans (by linarith : (2 : ℝ) ≤ 4 * ‖trimMass ζ q μ s‖))
  apply sum_le_sum
  intro i _
  unfold trimWeight
  split <;> simp

end
end
end Sudoku.Rect
