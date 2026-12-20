module

public import Sudoku.PinCharge

/-! # Row-dependent tilts in the forced mask estimate -/

namespace Sudoku.Pinning
@[expose] public section
open Network Masking Letters Finset Real
open Compression (volume)
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {c : Centres m} {H : Finset (Fin m)}
  {r q : Fin m → ℝ} {E T : ℝ} {p : Mask m}

def bill (z : Cell m → ℂ) (r q : Fin m → ℝ) (b : ℕ) (I : Finset (Fin m)) :=
  ∏ i ∈ I, fees z r q b I.card i

theorem by_symbol (p : Mask m) (q : Fin m → ℝ) :
    ∏ s, ∏ i ∈ Network.active p s, q i = ∏ i, q i ^ (p i).card := by
  simp only [Network.active,prod_filter]
  rw [prod_comm]
  simp

structure Estimate (z : Cell m → ℂ) (c : Centres m) (r : Fin m → ℝ)
    (H : Finset (Fin m)) (E : ℝ) : Prop where
  phase : ∀ e, ‖z e‖ = 1
  centre : ∀ i j, m * ‖c i j‖ ≤ 10
  error : ∀ i y, ‖residual z c i y‖ ≤ √(r i / m)
  nonneg : ∀ i, 0 ≤ r i
  minors : MinorBound (m/10) E (permMatrix z) H
  pos : 0 ≤ E

theorem mask_energy (hm : 0 < m) (s : Estimate z c r H E) (hp : p ∈ allowed H)
    (hq : ∀ i, 0 ≤ q i) (ht : 0 ≤ T)
    (hw : ∏ i, rowWeight m (p i).card ≤ T * ∏ i, (rebate * q i) ^ (p i).card)
    (y : Labels m) :
    outputEnergy (spectrum (weight H y) z c) p ≤
      (volume m ^ H.card * E^(m^2))^2 * T * ∏ a, bill z r q H.card (Network.active p a) := by
  let d : Fin m := ⟨0,hm⟩
  let I := Network.active p
  let F := fun a ↦ (4 * (500000 * reserve z ((I a).card + H.card)))^(I a).card
  let G := fun i ↦ (m * exp 1 * rebate * q i)
  have hd (a) : Disjoint H (I a) := by
    apply disjoint_left.mpr
    intro i hi h
    have he := (mem_filter.mp h).2
    rw [(mem_filter.mp hp).2.2 i hi] at he
    exact notMem_empty _ he
  have h := pinned_energy s.phase d (H := H) (y := y) (c := c) (p := p)
    (fun a ↦ prize_nn z _ (H.image (requests y a)))
    (fun a ↦ prize_mass hm z (I a).card H (requests y a))
    (fun x a ↦ forced_price hm s.phase s.centre (hd a) s.minors s.pos s.error s.nonneg
      (requests y a) (requests x a))
  have ht' : Letters.rowCost d p ≤ T * ∏ a, ∏ i ∈ I a, G i := by
    apply (row_cost_explicit d p).trans
    apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (m * exp 1)^markCount p)).trans_eq
    rw [show I = Network.active p by rfl,by_symbol,markCount,← prod_pow_eq_pow_sum,
      mul_left_comm,← prod_mul_distrib]
    simp only [G,← mul_pow,mul_assoc]
  have hF (a) : 0 ≤ F a := by
    have := reserve_pos z ((I a).card+H.card)
    unfold F
    positivity
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht'
    (prod_nonneg fun a _ ↦ hF a)) (sq_nonneg _)).trans
  have hB := prod_le_prod₀ (s := (univ : Finset (Symbol m))) (fun a _ ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg (hF a) (prod_nonneg fun i _ ↦
      show 0 ≤ G i by have := hq i; have := rebate_pos; unfold G; positivity)))
    (fun a _ ↦ price_charge hm z s.nonneg hq H.card E (I a))
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,prod_pow,pow_right_comm E] at hB
  apply le_trans _ (mul_le_mul_of_nonneg_left hB (mul_nonneg (sq_nonneg (volume m ^ H.card)) ht)
    |>.trans_eq (show _ = (volume m ^ H.card * E^(m^2))^2 * T *
      ∏ a, bill z r q H.card (Network.active p a) by unfold bill I; ring))
  exact le_of_eq (by unfold I G F; ring)

end
end
end Sudoku.Pinning
