module

public import Sudoku.RectangleCharges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-copy bound on the sparse disc, retaining the singleton discount -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Mesh Real Network Network.Letters
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {z : Array m k} {c : Centre m k}

def chargeScale (m : ℕ) (C : ℝ) (q : Mask m) :=
  (C / m)^markCount q * (1 / √m)^(singles q).card * (exp 1 * 2)^(singles q).card

theorem charged_coefficient (hk : k ≤ m) (d : Fin m) (p : Marks m k)
    {C : ℝ} (hC : 120000000 ≤ C)
    (h₁ : SingleBound f z c 120000000) (h₂ : PairBound f z c)
    (W : Symbol m → Fin m → ℝ) (hw : ∀ s y, 0 ≤ W s y)
    (hl : ∀ s, (Network.active (pad hk p) s).card ≤ 2 → W s = fun _ ↦ 1 / √m)
    (hh : ∀ (σ : BoxOrder m h) (u : Network.Labels m) (s : Symbol m),
      2 < (Network.active (pad hk p) s).card →
      ‖markRatio (permuted f σ) z c p (front hk u) s‖ ≤
        (C / m)^(Network.active (pad hk p) s).card *
          soloProduct (W s) (Network.active (pad hk p) s) (requests u s))
    (u : Network.Labels m) :
    ‖coefficient f z c p (front hk u)‖ ≤
      chargeScale m C (pad hk p) * factors (pad hk p) W (Letters.restrict d (pad hk p) u) := by
  let q := pad hk p
  let B := fun s ↦ (C / m)^(Network.active q s).card * rebate m (Network.active q s).card *
    soloProduct (W s) (Network.active q s) (requests u s)
  have hc : 0 < C := by linarith
  have hb (s) : 0 ≤ B s :=
    mul_nonneg (mul_nonneg (by positivity) (rebate_nn ..)) (solo_nonneg (hw s) _ _)
  apply (coefficient_bound f z c p (front hk u) (singles q) (chosen d q u) B hb ?_).trans_eq
  · unfold B
    rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,sum_active,rebate_prod,
      mul_right_comm,chargeScale]
    apply congrArg (chargeScale m C q * ·)
    apply prod_congr rfl
    intro s _
    apply solo_local
    intro i hi
    simp [Letters.restrict,trim,requests,show s ∈ pad hk p i from (mem_filter.mp hi).2]
  intro σ s
  by_cases ha : (Network.active q s).card ≤ 2
  · unfold B
    rw [hl s ha]
    exact small_charge hk d hC h₁ h₂ σ p u s ha
  have hn : (Network.active q s).card ≠ 1 := by omega
  have hs : s ∉ singles q := by simp [singles,hn]
  rw [ite_eq_right hs,mul_one]
  simp only [B,rebate,ite_eq_right hn,mul_one]
  exact hh σ u s (lt_of_not_ge ha)

def pairPrice (C : ℝ) (m : ℕ) := C^2 * 12 * exp 1 / m

def pairMajorant (C : ℝ) (q : Mask m) :=
  pairPrice C m ^ markCount q * ((exp 1 * 2)^2 / m)^(singles q).card *
    ∏ i, rowWeight m (q i).card

theorem charge_algebra (hm : 0 < m) (C : ℝ) (q : Mask m) :
    chargeScale m C q ^ 2 *
      ((∏ s, (4 * (3:ℝ))^(Network.active q s).card) *
        ((m * exp 1)^markCount q * ∏ i, rowWeight m (q i).card)) =
      pairMajorant C q := by
  have hp : pairPrice C m = (C / m)^2 * (4*3) * (m*exp 1) := by
    unfold pairPrice; field_simp; ring
  have he : ((1 / √(m:ℝ))^(singles q).card)^2 =
      (1 / (m:ℝ))^(singles q).card := by
    rw [pow_right_comm,div_pow,one_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [chargeScale,mul_pow,mul_pow _ _ 2,he,prod_pow_eq_pow_sum,sum_active,pairMajorant,hp,
    mul_pow (_ * _),mul_pow (_ ^ 2),pow_right_comm (C / m),div_pow (_ ^ 2),
    one_div,inv_pow,pow_right_comm (exp 1 * 2)]
  ring

theorem disc_energy_two (hm : 2 ≤ m) (hg : 10^16 ≤ growth m) (hk : k < m)
    (hz : Disc (64*radius m) (cutoff m) z) (f : Placement m h) :
    ∃ c, ∀ p : Marks m k, (∀ s, (Network.active (pad hk.le p) s).card ≤ 2) →
      massSq (vector f z c) p ≤ pairMajorant 120000000 (pad hk.le p) := by
  obtain ⟨c,h₁,h₂⟩ := disc_pair hm hg hk hz f
  refine ⟨c,?_⟩
  intro p ha
  let d : Fin m := ⟨0,by omega⟩
  have hm' := Fin.pos d
  let W := fun (_ : Symbol m) (_ : Fin m) ↦ 1 / √m
  have hw : ∀ s y, 0 ≤ W s y := by intros; unfold W; positivity
  have hb (s) : ((Network.active (pad hk.le p) s).card : ℝ) + ∑ y, (W s y)^2 ≤ 3 := by
    simp only [W,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,one_pow,
      sq_sqrt (Nat.cast_nonneg m),mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    linarith [show ((Network.active (pad hk.le p) s).card : ℝ) ≤ 2 by exact_mod_cast ha s]
  have hu := charged_coefficient hk.le d p (le_refl _) h₁ h₂ W hw (fun _ _ ↦ rfl)
    (fun _ _ s hs ↦ (not_lt_of_ge (ha s) hs).elim)
  apply (padded_contraction hk.le d (vector f z c) p (coefficient f z c p) (fun _ ↦ rfl)
    W hw (fun _ ↦ 3) hb _ hu).trans_eq
  rw [← pad_total hk.le p]
  exact charge_algebra hm' _ _

end
end
end Sudoku.Rect.Stack
