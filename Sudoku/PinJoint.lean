module

public import Sudoku.PinSeries

/-! # A uniform bound on the pinned vector at one frequency -/

namespace Sudoku.Pinning
@[expose] public section
open Network Masking Letters Finset Real
open Compression (volume volume_pos)
open scoped Classical
noncomputable section
variable {m : ℕ} {H : Finset (Fin m)} {z : Cell m → ℂ} {r q : Fin m → ℝ}
  {c : Centres m} {E η V R : ℝ}

theorem bill_masks (hm : 0 < m) (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∀ i, q i ≤ 3) (z : Cell m → ℂ) (b : ℕ) (P : Finset (Mask m)) :
    ∑ p ∈ P, ∏ a, bill z r q b (Network.active p a) ≤
      exp (2 * budget z r q b * (m:ℝ)^2) := by
  let e : Mask m ≃ (Symbol m → Finset (Fin m)) :=
    { toFun := Network.active
      invFun := fun f i ↦ univ.filter fun s ↦ i ∈ f s
      left_inv := by intro p; ext; simp [Network.active]
      right_inv := by intro f; ext; simp [Network.active] }
  have hn (I) : 0 ≤ bill z r q b I := prod_nonneg fun _ _ ↦ fees_nn hr hq _ _ _ _
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ P)
    (fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hn _)).trans
  rw [show (∑ p : Mask m, ∏ a, bill z r q b (Network.active p a)) =
    ∏ _a : Symbol m, ∑ I, bill z r q b I by
      rw [Fintype.prod_sum]
      exact e.sum_comp (fun f ↦ ∏ a, bill z r q b (f a)),
    prod_const,card_univ,Fintype.card_fin,mul_comm _ ((m:ℝ)^2),← Nat.cast_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ hn _) (bill_sum hm hr hq hu z b) _

theorem tilt_budget (hm : 0 < m) (hη : 0 < η)
    (J : Finset (Fin m)) (hr : ∑ i, r i ≤ R * m)
    (hv : reserve z (1+H.card) ≤ V)
    (hs : V ≤ cutoff η * m) :
    2 * budget z r (tilt η J) H.card ≤
      2 * ((η * V + 3 * R) / 10^10) + J.card * cutoff η := by
  have ht := tilt_mass hη J
  have hp := (reserve_pos _ _).trans_le hv
  have hb := mul_le_mul ht hv (reserve_pos _ _).le (by positivity)
  have hn := Nat.cast_nonneg (α := ℝ) J.card
  have hl : (J.card:ℝ) * V ≤ J.card * (cutoff η * m) :=
    mul_le_mul_of_nonneg_left hs hn
  unfold budget
  field_simp
  linarith [mul_nonneg hn hp.le]

def unpaid (H : Finset (Fin m)) (r : Fin m → ℝ) (i : Fin m) := if i ∈ H then 0 else r i

theorem unpaid_nn (H : Finset (Fin m)) (hr : ∀ i, 0 ≤ r i) (i) : 0 ≤ unpaid H r i := by
  unfold unpaid
  split <;> simp [hr]

theorem omit_pins {p : Mask m} (hp : p ∈ allowed H) (z : Cell m → ℂ) (r q : Fin m → ℝ) :
    ∏ a, bill z r q H.card (Network.active p a) =
      ∏ a, bill z (unpaid H r) q H.card (Network.active p a) := by
  apply prod_congr rfl
  intro a _
  apply prod_congr rfl
  intro i hi
  have hn : i ∉ H := by
    intro h
    have ht := (mem_filter.mp hi).2
    rw [(mem_filter.mp hp).2.2 i h] at ht
    exact notMem_empty _ ht
  simp [fees,unpaid,hn]

theorem group_energy (hm : 0 < m) (s : Estimate z c r H E)
    (hη : 0 < η) (hu : η ≤ 1) (hr : ∑ i, unpaid H r i ≤ R * m)
    (hv : reserve z (1+H.card) ≤ V) (hs : V ≤ cutoff η * m)
    (y : Labels m) (J : Finset (Fin m)) :
    ∑ p ∈ (allowed H).filter (fun p ↦ frequent η p = J),
      outputEnergy (spectrum (weight H y) z c) p ≤
        (volume m ^ H.card * E^(m^2) * exp (((η * V + 3 * R) / 10^10) * (m:ℝ)^2))^2 := by
  have hq := fun i ↦ (tilt_bounds hη hu J i).1
  have ht := fun i ↦ (tilt_bounds hη hu J i).2
  apply (sum_le_sum fun p hp ↦ mask_energy hm s (mem_filter.mp hp).1 hq
    (exp_pos (-(J.card:ℝ) * (cutoff η * (m:ℝ)^2))).le
    (by
      rw [← (mem_filter.mp hp).2]
      exact tilted_rows hm hη (mem_filter.mp (mem_filter.mp hp).1).2.1) y
      |>.trans_eq (congrArg (_ * ·) (omit_pins (mem_filter.mp hp).1 z r _))).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (bill_masks hm (unpaid_nn H s.nonneg) hq ht z H.card _)
    (mul_nonneg (sq_nonneg _) (exp_pos _).le)).trans
  rw [mul_assoc,← exp_add,mul_pow _ (exp _),← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right (tilt_budget hm hη J hr hv hs)
    (sq_nonneg (m:ℝ))]

theorem pin_joint (hm : 0 < m) (s : Estimate z c r H E)
    (hη : 0 < η) (hu : η ≤ 1) (hr : ∑ i, unpaid H r i ≤ R * m)
    (hv : reserve z (1+H.card) ≤ V) (hs : V ≤ cutoff η * m)
    (y : Labels m) :
    joint (allowed H) (spectrum (weight H y) z c) ≤
      volume m ^ H.card * E^(m^2) * exp (m + ((η * V + 3 * R) / 10^10) * (m:ℝ)^2) := by
  have := volume_pos m
  have := s.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [joint_square,← sum_fiberwise (allowed H) (frequent η)]
  apply (sum_le_sum fun J _ ↦ group_energy hm s hη hu hr hv hs y J).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,exp_add]
  have hh : (2:ℝ)^m ≤ exp m ^ 2 := by
    rw [← exp_nat_mul]
    push_cast
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 2]) _
  apply (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq
  ring

theorem coarse_joint (hm : 0 < m) (s : Estimate z c r H E)
    (hr : ∑ i, unpaid H r i ≤ R * m) (hv : reserve z (1+H.card) ≤ V)
    (y : Labels m) :
    joint (allowed H) (spectrum (weight H y) z c) ≤
      volume m ^ H.card * E^(m^2) * exp (((V + 3 * R) / 10^10) * (m:ℝ)^2) := by
  have := volume_pos m
  have := s.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [joint_square]
  apply (sum_le_sum fun p hp ↦ mask_energy hm s hp (fun _ ↦ zero_le_one) zero_le_one
    (by simpa [markCount,prod_pow_eq_pow_sum] using limited_rows hm (mem_filter.mp hp).2.1) y
      |>.trans_eq (congrArg (_ * ·) (omit_pins hp z r _))).trans
  rw [← mul_sum,mul_one,mul_pow _ (exp _),← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (bill_masks hm (unpaid_nn H s.nonneg) (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num)
    z H.card _).trans
  rw [exp_le_exp,budget,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  push_cast
  rw [← mul_assoc 2 ((_ + _) / _) ((m:ℝ)^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  field_simp
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) m)]

end
end
end Sudoku.Pinning
