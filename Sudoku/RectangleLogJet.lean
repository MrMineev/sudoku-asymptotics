module

public import Sudoku.RectangleSix
public import Sudoku.DiagonalJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Logarithmic jets under analytic changes of the averaging law -/

namespace Sudoku.Rect
@[expose] public section
open Mesh AnalyticWeights Finset Metric Filter Topology
noncomputable section

def logJet (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => u (n+1) - ∑ i : Fin n,
      (n.choose (i.val+1) : ℂ) * u (i.val+1) * logJet u (n-i.val)
termination_by n => n
decreasing_by omega

def jetSix (u : ℕ → ℂ) := ∑ i ∈ range 7, logJet u i / i.factorial

def logPolynomial (u : ℕ → ℂ) :=
  u 2 / 2 + u 3 / 6 + u 4 / 24 + u 5 / 120 + u 6 / 720 -
    (u 2)^2 / 8 - u 2 * u 3 / 12 - u 2 * u 4 / 48 -
    (u 3)^2 / 72 + (u 2)^3 / 24

theorem jetSix_polynomial {u : ℕ → ℂ} (hu : u 1 = 0) :
    jetSix u = logPolynomial u := by
  have step (n : ℕ) : logJet u (n+1) = u (n+1) - ∑ i ∈ range n,
      (n.choose (i+1) : ℂ) * u (i+1) * logJet u (n-i) := by
    rw [logJet,← Fin.sum_univ_eq_sum_range]
  have h₀ : logJet u 0 = 0 := by rw [logJet]
  have h₁ := step 0
  have h₂ := step 1
  have h₃ := step 2
  have h₄ := step 3
  have h₅ := step 4
  have h₆ := step 5
  norm_num [sum_range_succ,hu,Nat.choose] at h₁ h₂ h₃ h₄ h₅ h₆
  norm_num [jetSix,logPolynomial,sum_range_succ,h₀,h₁,h₂,h₃,h₄,h₅,h₆,Nat.factorial]
  ring

theorem logJet_eq {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (h : f 0 = 1) (n : ℕ) :
    logJet (jet f) n = jet (fun z ↦ Complex.log (f z)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [logJet,jet,h]
    | succ n =>
      have he := log_jet_step ha h n
      rw [jetProduct,sum_range_succ',← Fin.sum_univ_eq_sum_range] at he
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,show jet f 0 = 1 by simp [jet,h],
        Nat.sub_zero] at he
      rw [logJet,he,sub_eq_iff_eq_add,add_comm _ (jet _ _)]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih _ (by omega),show n-(i.val+1)+1 = n-i.val by omega]

theorem logSix_eq {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (h : f 0 = 1) :
    logSix f = jetSix (jet f) := by
  simp only [jetSix,logJet_eq ha h,logSix,coeffAtZero,jet]

theorem jetSix_diff {u : ℂ → ℕ → ℂ} (hu : ∀ n, Differentiable ℂ (fun t ↦ u t n)) :
    Differentiable ℂ (fun t ↦ jetSix (u t)) := by
  have hd (n : ℕ) : Differentiable ℂ (fun t ↦ logJet (u t) n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp only [logJet]; exact differentiable_const _
      | succ n =>
        simp only [logJet]
        apply (hu _).sub
        apply Differentiable.fun_sum
        intro i _
        exact ((hu _).const_mul _).mul (ih (n-i.val) (by omega))
  exact Differentiable.fun_sum fun i _ ↦ (hd i).div_const _

theorem logSix_bound {m : ℕ} (hm : 1 ≤ m) {F L : ℂ → ℂ} (h₀ : L 0 = 0)
    (h : ∀ a ∈ closedBall (0:ℂ) (1/m:ℝ), DifferentiableAt ℂ L a ∧
      ‖L a‖ ≤ (m:ℝ)^2 ∧ Complex.exp (L a) = F a) :
    ‖logSix F‖ ≤ 7*(m:ℝ)^8 := by
  have hp : 0 < 1/(m:ℝ) := by positivity
  have hc := (h 0 (mem_closedBall_self hp.le)).1.continuousAt
  have ht : ∀ᶠ a in 𝓝 0, ‖L a‖ < Real.pi :=
    hc.norm.eventually (gt_mem_nhds (by simpa [h₀] using Real.pi_pos))
  have he : L =ᶠ[𝓝 0] fun a ↦ Complex.log (F a) := by
    filter_upwards [ht,closedBall_mem_nhds (0:ℂ) hp] with a ha hu
    have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt ha)
    rw [← (h a hu).2.2,Complex.log_exp hi.1 hi.2.le]
  have hd : DifferentiableOn ℂ L (closedBall (0:ℂ) (1/m:ℝ)) :=
    fun a ha ↦ (h a ha).1.differentiableWithinAt
  apply (norm_sum_le _ _).trans
  suffices ∀ i ∈ range 7, ‖coeffAtZero (fun a ↦ Complex.log (F a)) i‖ ≤ (m:ℝ)^8 by
    simpa using sum_le_sum this
  intro i hi
  rw [coeffAtZero,← he.iteratedDeriv_eq i,norm_div,Complex.norm_natCast]
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hp
    (hd.diffContOnCl_ball (Set.Subset.refl _)) (fun a ha ↦ (h a (sphere_subset_closedBall ha)).2.1)
  apply (div_le_div_of_nonneg_right hb (by positivity)).trans
  apply le_trans _ (pow_le_pow_right₀ (by exact_mod_cast hm : 1 ≤ (m:ℝ))
    (show i+2 ≤ 8 by have := mem_range.mp hi; omega))
  rw [pow_add,div_pow,one_pow]
  exact le_of_eq (by field_simp)

end
end
end Sudoku.Rect
