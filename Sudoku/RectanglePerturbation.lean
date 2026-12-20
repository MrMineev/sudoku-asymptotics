module

public import Sudoku.RectangleTruncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted discrepancy between the full and local Poisson laws -/

namespace Sudoku.Rect
@[expose] public section
open Finset Real Mesh AnalyticWeights
noncomputable section
variable {m μ q : ℕ} {ζ : ℂ} {s : ℝ}

def perturbCost (m : ℕ) := 5 * exp (-(growth m)^2 / 16)

theorem weighted_trim [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hn : m ≤ μ) (hu : μ ≤ m^2) (hq : μ^2 < q)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hs : 0 < s) (hc : growth m ^ 2 ≤ 2*μ*s^2)
    (B : ℂ → ℝ) (hb : ∀ z, 0 ≤ B z)
    (hi : ∀ z, ‖z-1‖ < s → B z ≤ exp (growth m ^ 2 / 16))
    (ho : ∀ z, s ≤ ‖z-1‖ → B z ≤ exp (μ * ‖z-1‖^2 / 4)) :
    (∑ i : Fin q, ‖cellWeight ζ μ i - trimLaw ζ μ s i‖ * B (meshPoint ζ i)) ≤
      perturbCost m := by
  have hq' := NeZero.pos q
  have hm' : 0 < m := by omega
  have hμ : 0 < μ := by omega
  have hlaw := trim_law hz hm hn hu hq hg hl hs hc
  have hmass := trim_mass hz (by omega) hn hu hq hg hl hs hc
  let E := exp (-(growth m)^2 / 16)
  have hE : 0 < E := exp_pos _
  have hb' : log μ ≤ 2 * log m := by
    simpa only [Nat.cast_pow,log_pow,Nat.cast_ofNat] using
      log_le_log (by positivity : 0 < (μ:ℝ)) (Nat.cast_le.mpr hu)
  have he (i : Fin q) :
      ‖cellWeight ζ μ i - trimLaw ζ μ s i‖ * B (meshPoint ζ i) ≤
        E / q + ‖trimLaw ζ μ s i‖ * E := by
    by_cases ht : s ≤ ‖meshPoint ζ i - 1‖
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [show trimLaw ζ μ s i = 0 by simp [trimLaw,trimWeight,ht],sub_zero,
        cellWeight,norm_div,Complex.norm_natCast,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hv : ‖meshPoint ζ i‖ = 1 := by simp [meshPoint,hz.norm'_eq_one (NeZero.ne q)]
      have ha : exp (1 / μ) / Mesh.mass μ ≤ exp (1 / μ) * (3 * μ) := by
        rw [div_le_iff₀ (mass_pos hμ),mul_assoc]
        exact le_mul_of_one_le_right (exp_pos _).le (mass_lower hμ)
      have hx := (poisson_decay (by omega : 10 ≤ μ) hv).trans
        (mul_le_mul_of_nonneg_right ha (by unfold kernel; positivity))
      apply (mul_le_mul hx (ho _ ht) (hb _) (by unfold kernel; positivity)).trans
      have hy := pow_le_pow_left₀ hs.le ht 2
      unfold E
      rw [show 3 * (μ : ℝ) = exp (log 3 + log μ) by
        rw [exp_add,exp_log (by norm_num),exp_log (by positivity)],kernel,
        ← exp_add,← exp_add,← exp_add,exp_le_exp,Scaling.phase_sq hv]
      rw [Scaling.phase_sq hv] at hy
      have hi' := one_div_le_one_div_of_le (by norm_num) (show (1:ℝ) ≤ μ by exact_mod_cast hμ)
      nlinarith only [hg,hl,hb',hc,hi',log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
        mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) μ)]
    apply le_add_of_nonneg_of_le (by positivity)
    have hnz : trimMass ζ q μ s ≠ 0 := by
      intro he
      have hu := hlaw.mass
      simp [trimLaw,he] at hu
    have hx : cellWeight ζ μ i - trimLaw ζ μ s i =
        trimLaw ζ μ s i * (trimMass ζ q μ s - 1) := by
      rw [mul_sub,mul_one,trimLaw,div_mul_cancel₀ _ hnz,trimWeight,ite_eq_right ht]
    rw [hx,norm_mul,mul_assoc,norm_sub_rev _ 1]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (mul_le_mul hmass (hi _ (lt_of_not_ge ht)) (hb _) (by unfold trimCost; positivity)).trans
    unfold trimCost E
    rw [← exp_add]
    exact le_of_eq (by congr 1; ring)
  apply (sum_le_sum fun i _ ↦ he i).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity),← sum_mul]
  change _ ≤ 5*E
  linarith [mul_le_mul_of_nonneg_right hlaw.variation hE.le]

end
end
end Sudoku.Rect
