module

public import Sudoku.AnalyticWeights
public import Sudoku.ProductTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Near-cell law and absolute cost of a far cell -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Filter Real AnalyticWeights
noncomputable section
variable {ζ : ℂ} {q m : ℕ}

def meshPoint (ζ : ℂ) (k : Fin q) := ζ ^ k.val

def cellWeight (ζ : ℂ) (m : ℕ) (k : Fin q) :=
  poissonWeight m (meshPoint ζ k) / (q : ℂ)

def nearWeight (ζ : ℂ) (m : ℕ) (k : Fin q) :=
  if radius m ≤ ‖meshPoint ζ k - 1‖ then 0 else cellWeight ζ m k

def nearMass (ζ : ℂ) (q m : ℕ) := ∑ k : Fin q, nearWeight ζ m k

def nearLaw (ζ : ℂ) (m : ℕ) (k : Fin q) :=
  nearWeight ζ m k / nearMass ζ q m

theorem cell_variation [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hq : 4*m < q) : ∑ k : Fin q, ‖cellWeight ζ m k‖ ≤ 2 := by
  have hp := NeZero.pos q
  have hm' : 0 < m := by omega
  have h (k : Fin q) : ‖cellWeight ζ m k‖ ≤
      exp (1 / m) / mass m * kernel m (ζ ^ k.val) / q := by
    rw [cellWeight, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (poisson_decay (by omega)
      (by simp [meshPoint,hz.norm'_eq_one (NeZero.ne q)])) (by positivity)
  apply (sum_le_sum fun i _ ↦ h i).trans
  rw [← sum_div, ← mul_sum]
  have hn := mass_pos hm'
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (scalar_mass hz hm' hq le_rfl) (by positivity)) (by positivity)).trans
  have he : exp (402 / (m : ℝ)) ≤ 2 := by
    have ht : 402 / (m : ℝ) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show (1000 : ℝ) ≤ m by exact_mod_cast hm]
    apply (exp_le_exp.mpr ht).trans
    exact (exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).trans (by norm_num)
  apply le_trans _ he
  rw [show 402 / (m : ℝ) = 1 / m + 401 / m by ring,exp_add]
  exact le_of_eq (by field_simp)

def farCost (m : ℕ) := exp (-(growth m)^2 / 4)

theorem far_variation [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 10 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000) :
    ∑ k : Fin q, ‖cellWeight ζ m k - nearWeight ζ m k‖ ≤ farCost m := by
  have hp := NeZero.pos q
  have hm' : 0 < m := by omega
  have hr : (1 : ℝ) ≤ m := by exact_mod_cast hm'
  have hn := mass_pos hm'
  have h (k : Fin q) : ‖cellWeight ζ m k - nearWeight ζ m k‖ ≤ farCost m / q := by
    rw [nearWeight]
    split
    · next hk =>
      rw [sub_zero, cellWeight, norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hu : ‖meshPoint ζ k‖ = 1 := by simp [meshPoint,hz.norm'_eq_one (NeZero.ne q)]
      apply (poisson_decay hm hu).trans
      have hb := pow_le_pow_left₀ (by unfold radius; positivity : 0 ≤ radius m) hk 2
      rw [Scaling.phase_sq hu] at hb
      have he : (m : ℝ) * radius m^2 = growth m^2 := by
        have : 0 < growth m := by linarith
        rw [← growth_pow m,radius]
        field_simp
      have hs : exp (1 / m) / mass m ≤ exp (1 / m) * (3 * m) := by
        rw [div_le_iff₀ hn, mul_assoc]
        exact le_mul_of_one_le_right (exp_pos _).le (mass_lower hm')
      apply (mul_le_mul_of_nonneg_right hs (by unfold kernel; positivity)).trans
      rw [show 3 * (m : ℝ) = exp (log 3 + log m) by
        rw [exp_add,exp_log (by norm_num),exp_log (by positivity)], kernel, farCost,
        ← exp_add, ← exp_add, exp_le_exp]
      have hs' := one_div_le_one_div_of_le (by norm_num) hr
      nlinarith only [hg,hl,hs',log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3),
        he,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) m)]
    rw [sub_self,norm_zero]
    unfold farCost
    positivity
  apply (sum_le_sum fun i _ ↦ h i).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem near_mass [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 10 ≤ m)
    (hq : m^2 < q) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000) :
    ‖1 - nearMass ζ q m‖ ≤ farCost m := by
  have ht : ∑ k : Fin q, cellWeight ζ m k = 1 := by
    simpa [cellWeight, meshPoint, ← sum_div, moment, cellAverage] using
      moment_zero (by omega) hz hq
  rw [← ht, nearMass, ← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (far_variation hz hm hg hl)

theorem near_law [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hq : m^2 < q) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000) :
    LocalLaw (meshPoint (q := q) ζ) (nearLaw ζ m) 1 (radius m) := by
  have hp : 0 < growth m := by linarith
  have hn : 1/2 ≤ ‖nearMass ζ q m‖ := by
    have he : farCost m ≤ 1/2 := by
      rw [farCost,neg_div,exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [add_one_le_exp (growth m^2/4)])
    have ht := norm_le_norm_sub_add 1 (nearMass ζ q m)
    rw [norm_one] at ht
    linarith [near_mass hz (by omega) hq hg hl]
  have hpos : 0 < ‖nearMass ζ q m‖ := by linarith
  refine ⟨by unfold radius; positivity, ?_, ?_, ?_⟩
  · intro i hi
    rw [dist_eq_norm_sub]
    exact le_of_not_ge fun he ↦ hi (by simp [nearLaw,nearWeight,he])
  · unfold nearLaw
    rw [← sum_div]
    exact div_self (norm_pos_iff.mp hpos)
  simp only [nearLaw, norm_div, ← sum_div]
  rw [div_le_iff₀ hpos]
  have ht := cell_variation hz hm (show 4*m < q by nlinarith)
  apply le_trans _ (ht.trans (by linarith : (2 : ℝ) ≤ 4 * ‖nearMass ζ q m‖))
  apply sum_le_sum
  intro k _
  unfold nearWeight
  split <;> simp

end
end
end Sudoku.Mesh
