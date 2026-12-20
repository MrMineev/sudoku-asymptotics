module

public import Sudoku.StableAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith

/-! # A branch of the logarithm from successive coordinate averages

Only the quotient at a single elimination lies near one. Sum its principal
logarithm over eliminations rather than taking the log of the final value.
-/

namespace Sudoku.AnalyticWeights
@[expose] public section
open Finset Metric
open scoped Classical
noncomputable section
variable {ι J : Type} [Fintype ι] [Fintype J] {x p : ι → ℂ} {r : ℝ}
  {f : ℂ → (J → ℂ) → ℂ} {U : Set ℂ}

theorem LocalLaw.partial_diff (h : LocalLaw x p 1 r) {a : ℂ}
    (hd : ∀ z, inside 1 r z → DifferentiableAt ℂ (fun b ↦ f b z) a)
    (S : Finset J) : DifferentiableAt ℂ (fun b ↦ partialAvg x p S (f b) 1) a := by
  unfold partialAvg
  apply DifferentiableAt.fun_sum
  intro t _
  by_cases ht : (∏ i, p (t i)) = 0
  · simp only [ht,zero_mul]
    exact differentiableAt_const _
  apply DifferentiableAt.const_mul
  apply hd
  intro i
  unfold fixCells
  split
  · exact h.mem (fun he ↦ ht (prod_eq_zero (mem_univ i) he))
  exact mem_ball_self (by linarith [h.pos])

theorem LocalLaw.partial_one (h : LocalLaw x p 1 r) {g : (J → ℂ) → ℂ}
    (hg : ∀ z, g z = 1) (S : Finset J) : partialAvg x p S g 1 = 1 := by
  have he := h.partial_empty g 1
  simp only [partialAvg,hg] at he ⊢
  exact he

theorem LocalLaw.average_log (h : LocalLaw x p 1 r)
    (hs : ∀ a ∈ U, Stable 1 r (f a))
    (hd : ∀ a ∈ U, ∀ z, inside 1 r z → DifferentiableAt ℂ (fun b ↦ f b z) a)
    (h₀ : ∀ z, f 0 z = 1) (S : Finset J) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ ∀ a ∈ U, DifferentiableAt ℂ L a ∧
      ‖L a‖ ≤ S.card ∧ Complex.exp (L a) * f a 1 = partialAvg x p S (f a) 1 := by
  let A := fun (T : Finset J) (a : ℂ) ↦ partialAvg x p T (f a) 1
  have hy : inside 1 r (1 : J → ℂ) := fun _ ↦ mem_ball_self (by linarith [h.pos])
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 0,rfl,fun _ _ ↦ ⟨differentiableAt_const _,by simp,
      by simp [h.partial_empty]⟩⟩
  | @insert j S hj ih =>
    obtain ⟨L,hL,hb⟩ := ih
    let D := fun a ↦ A (insert j S) a / A S a
    refine ⟨fun a ↦ Complex.log (D a) + L a,by simp [D,A,h.partial_one h₀,hL],?_⟩
    intro a ha
    obtain ⟨hl,hn,he⟩ := hb a ha
    have hnz : A S a ≠ 0 := (h.stable_partial (hs a ha) S).nz _ hy
    have hu : ‖D a - 1‖ ≤ 1/2 := by
      rw [show D a = _ from rfl,div_sub_one hnz,norm_div,div_le_iff₀ (norm_pos_iff.mpr hnz),
        one_div,inv_mul_eq_div]
      exact h.partial_step (hs a ha) hj hy rfl
    have hp : D a ∈ Complex.slitPlane := by
      simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one
        (hu.trans_lt (by norm_num))
    refine ⟨(((h.partial_diff (hd a ha) _).div (h.partial_diff (hd a ha) _) hnz).clog hp).add hl,
      (norm_add_le _ _).trans ?_,?_⟩
    · have ht := Complex.norm_log_one_add_half_le_self hu
      rw [add_sub_cancel] at ht
      rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
      linarith
    rw [Complex.exp_add,mul_assoc,he,Complex.exp_log (Complex.slitPlane_ne_zero hp)]
    exact div_mul_cancel₀ _ hnz

end
end
end Sudoku.AnalyticWeights
