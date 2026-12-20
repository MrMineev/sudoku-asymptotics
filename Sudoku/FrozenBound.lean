module

public import Sudoku.FrozenSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common envelope for the central term and all frozen terms -/

namespace Sudoku.Mesh
@[expose] public section
open Finset AnalyticWeights Real Metric
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ} {A ε : ℝ} {G : Finset (Cell m) → (Cell m → ℂ) → ℂ}

def penalty (m : ℕ) := exp 4718592 * farCost m

def budget (m : ℕ) (A ε : ℝ) := (A + 1) * (1+ε)^(m^2)

def allot (F : Finset (Cell m)) := penalty m ^ F.card * (1+farCost m)^Fᶜ.card

structure ComparisonScheme (ζ : ℂ) (q m : ℕ) (A ε : ℝ)
    (G : Finset (Cell m) → (Cell m → ℂ) → ℂ) : Prop where
  step : Scheme (meshPoint (q := q) ζ) (nearLaw ζ m) 1 (radius m) ε G
  nonneg : 0 ≤ A
  initial : ∀ z, inside 1 (radius m) z →
    ‖comparisonRatio z - Complex.exp (G ∅ z)‖ ≤ A * ‖Complex.exp (G ∅ z)‖

theorem outer_bound [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hq : m^2 < q) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (F : Finset (Cell m)) :
    ∑ k : Cell m → Fin q, ‖∏ e, outerWeight ζ F e (k e)‖ ≤
      farCost m ^ F.card * (1+farCost m)^Fᶜ.card := by
  have hp := NeZero.pos q
  simp_rw [norm_prod]
  rw [← Fintype.prod_sum (fun e (a : Fin q) ↦ ‖outerWeight ζ F e a‖),
    ← prod_mul_prod_compl F]
  have h₁ : ∏ e ∈ F, ∑ a : Fin q, ‖outerWeight ζ F e a‖ ≤ farCost m ^ F.card := by
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    intro e he
    simp only [outerWeight,ite_eq_left he,farWeight]
    exact far_variation hz (by omega) hg hl
  apply mul_le_mul h₁ _ (prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    (by unfold farCost; positivity)
  rw [← prod_const]
  apply prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
  intro e he
  simp only [outerWeight,ite_eq_right (mem_compl.mp he),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,norm_div,Complex.norm_natCast,mul_div_cancel₀ _ (show (q : ℝ) ≠ 0 by positivity)]
  have hn := norm_le_norm_sub_add (nearMass ζ q m) 1
  rw [norm_sub_rev,norm_one] at hn
  linarith [near_mass hz (by omega) hq hg hl]

private theorem frozen_bound_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hq : m^2 < q) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (s : ComparisonScheme ζ q m A ε G) (F : Finset (Cell m)) (hf : F.card < cutoff m) :
    ‖frozenSum ζ q F‖ ≤ allot F * budget m A ε * ‖Complex.exp (G univ 1)‖ := by
  have hm' : 0 < m := by omega
  have hr : 0 < radius m := by unfold radius growth; positivity
  have ha := s.nonneg
  have ht := s.step.nonneg
  have he (k : Cell m → Fin q) : ‖partialAvg (meshPoint ζ) (nearLaw (q := q) ζ m)
      univ (frozenRatio F (phase ζ k)) 1‖ ≤
      exp (4718592 * F.card) * budget m A ε * ‖Complex.exp (G univ 1)‖ := by
    have hu (e) : ‖phase ζ k e‖ = 1 := by simp [phase,hz.norm'_eq_one (NeZero.ne q)]
    have hi (z) (hz' : inside 1 (radius m) z) :
        ‖frozenRatio F (phase ζ k) z‖ ≤
        (exp (4718592 * F.card) * (A+1)) * ‖Complex.exp (G ∅ z)‖ := by
      apply (frozen_bound hm' hr (enlarged_cutoff hg hf) hu hz').trans
      have hv := (norm_le_norm_sub_add (comparisonRatio z) (Complex.exp (G ∅ z))).trans
        (add_le_add (s.initial z hz') le_rfl)
      exact (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans_eq (by ring)
    apply (s.step.majorize (near_law hz hm hq hg hl)
      (frozen_regular hm' hr (enlarged_cutoff hg hf) hu) (by positivity) hi
      univ 1 (fun _ ↦ mem_ball_self (by positivity))).trans_eq
    rw [card_univ,show Fintype.card (Cell m) = m^2 by simp [Cell,sq],budget]
    ring
  unfold frozenSum freezeSum
  unfold frozenRatio at he
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  apply (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (he k) (norm_nonneg _)).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (outer_bound hz hm hq hg hl F)
    (by unfold budget; positivity)).trans_eq
  rw [allot,penalty,mul_pow,← exp_nat_mul,mul_comm (F.card : ℝ)]
  ring

private theorem pow_error {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (he : ‖1-z‖ ≤ t) (n : ℕ) :
    ‖z^n - 1‖ ≤ (1+t)^n - 1 := by
  rw [norm_sub_rev] at he
  have hz := norm_le_norm_sub_add z 1
  rw [norm_one] at hz
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show z^n*z-1 = z^n*(z-1)+(z^n-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow]
    exact (add_le_add (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
      (by linarith : ‖z‖ ≤ 1+t) n) he (norm_nonneg _) (by positivity)) ih).trans_eq (by ring)

private theorem central_bound [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hq : m^2 < q) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (s : ComparisonScheme ζ q m A ε G) :
    ‖frozenSum ζ q (∅ : Finset (Cell m)) - Complex.exp (G univ 1)‖ ≤
      (allot (∅ : Finset (Cell m)) * budget m A ε - 1) * ‖Complex.exp (G univ 1)‖ := by
  have h := near_law hz hm hq hg hl
  have h₀ : (∅ : Finset (Cell m)).card < cutoff m := by simp [cutoff]
  have hr : regular 1 (radius m) (comparisonRatio (m := m)) := by
    have he : frozenRatio ∅ (1 : Cell m → ℂ) = comparisonRatio := by
      funext z
      rw [frozenRatio,show freeze ∅ 1 z = z by funext i; simp [freeze]]
    rw [← he]
    exact frozen_regular (by omega) h.pos (enlarged_cutoff hg h₀) (by simp)
  let P := partialAvg (meshPoint (q := q) ζ) (nearLaw ζ m) univ (comparisonRatio (m := m)) 1
  let B := Complex.exp (G univ 1)
  have he : ‖P-B‖ ≤ (budget m A ε - 1) * ‖B‖ := by
    have hi := s.step.propagate h hr (a := 1) s.nonneg
      (by simpa using s.initial) univ 1 (fun _ ↦ mem_ball_self (by linarith [h.pos]))
    simpa only [P,B,budget,one_mul,norm_one,card_univ,show Fintype.card (Cell m) = m^2 by simp [Cell,sq]]
      using hi
  have hp : ‖P‖ ≤ budget m A ε * ‖B‖ := by linarith [norm_le_norm_sub_add P B]
  have hc : frozenSum ζ q (∅ : Finset (Cell m)) = nearMass ζ q m ^ (m^2) * P := by
    have ht (k : Cell m → Fin q) : frozenRatio ∅ (phase ζ k) = comparisonRatio := by
      funext z
      rw [frozenRatio,show freeze ∅ (phase ζ k) z = z by funext i; simp [freeze]]
    unfold frozenSum freezeSum
    unfold frozenRatio at ht
    simp_rw [ht,← sum_mul]
    rw [← Fintype.prod_sum (fun e (a : Fin q) ↦ outerWeight ζ ∅ e a)]
    simp [outerWeight,Cell,sq,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℂ) ≠ 0),P]
  have hf := pow_error (by unfold farCost; positivity) (near_mass hz (by omega) hq hg hl) (m^2)
  rw [hc,allot,card_empty,pow_zero,one_mul,compl_empty,card_univ,
    show Fintype.card (Cell m) = m^2 by simp [Cell,sq]]
  apply (norm_sub_le_norm_sub_add_norm_sub _ P _).trans
  rw [← sub_one_mul,norm_mul]
  exact (add_le_add (mul_le_mul hf hp (norm_nonneg _) ((norm_nonneg _).trans hf)) he).trans_eq
    (by unfold B; ring)

theorem comparison_bound [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hq : m^2 < q) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (s : ComparisonScheme ζ q m A ε G) :
    ‖productAverage ζ q ((rawRegion m).indicator comparisonRatio) - Complex.exp (G univ 1)‖ ≤
      ((penalty m + (1+farCost m))^(m^2) * budget m A ε - 1) * ‖Complex.exp (G univ 1)‖ := by
  have h := near_law hz hm hq hg hl
  have hn : nearMass ζ q m ≠ 0 := by
    intro hn
    have ht := h.mass
    simp [nearLaw,hn] at ht
  let B := Complex.exp (G univ 1)
  let P := fun F : Finset (Cell m) ↦ if F.card < cutoff m then frozenSum ζ q F else 0
  let D := fun F : Finset (Cell m) ↦ if F = ∅ then (1 : ℝ) else 0
  have hb : 0 ≤ budget m A ε := by
    have := s.nonneg
    have := s.step.nonneg
    unfold budget
    positivity
  have he (F : Finset (Cell m)) :
      ‖P F - (D F : ℂ) * B‖ ≤ (allot F * budget m A ε - D F) * ‖B‖ := by
    by_cases hF : F = ∅
    · subst F
      have hf : (∅ : Finset (Cell m)).card < cutoff m := by simp [cutoff]
      simp only [P,D,ite_eq_left hf,ite_true,Complex.ofReal_one,one_mul]
      exact central_bound hz hm hq hg hl s
    simp only [P,D,ite_eq_right hF,Complex.ofReal_zero,zero_mul,sub_zero]
    split
    · next hf => exact frozen_bound_sum hz hm hq hg hl s F hf
    rw [norm_zero]
    unfold allot penalty farCost
    positivity
  have ha : ∑ F : Finset (Cell m), allot F = (penalty m + (1+farCost m))^(m^2) := by
    simpa only [allot,prod_const,card_univ,show Fintype.card (Cell m) = m^2 by simp [Cell,sq]]
      using (Fintype.prod_add (fun _ : Cell m ↦ penalty m) (fun _ ↦ 1+farCost m)).symm
  have hd : ∑ F, D F = 1 := by simp [D]
  have ht := (norm_sum_le _ _).trans (sum_le_sum (s := univ) fun F _ ↦ he F)
  rw [sum_sub_distrib,← sum_mul,← Complex.ofReal_sum,hd,Complex.ofReal_one,one_mul,
    ← sum_mul,sum_sub_distrib,← sum_mul,ha,hd] at ht
  rw [frozen_expansion h hn]
  exact ht

end
end
end Sudoku.Mesh
