module

public import Sudoku.RectangleWindowLines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keep the gain on each unmarked symbol, with a small surcharge per mark -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Network.Masking Pinning
open scoped Classical
noncomputable section
variable {m k : ℕ} {hk : k ≤ m} {H : Finset (Fin m)} {z : Cell m → ℂ}
  {c : Centres m} {r : Fin m → ℝ} {E η V : ℝ} {P : Finset (Marks m k)}

def raised (η : ℝ) (J : Finset (Fin m)) (i : Fin m) := (1.01:ℝ)^2 * tilt η J i

theorem raised_bounds (hη : 0 < η) (hu : η ≤ 1) (J : Finset (Fin m)) (i : Fin m) :
    0 ≤ raised η J i ∧ raised η J i ≤ 3 := by
  unfold raised tilt
  split <;> constructor <;> linarith [exp_one_lt_d9,exp_pos 1]

theorem raised_budget (hm : 0 < m) (hη : 0 < η)
    (J : Finset (Fin m)) (hr : ∑ i, r i = 0)
    (hv : reserve z (1+H.card) ≤ V) (hs : V ≤ cutoff η * m) :
    2 * budget z r (raised η J) H.card ≤
      2 * (η * V) + J.card * cutoff η := by
  have hp := (reserve_pos _ _).trans_le hv
  have hb := mul_le_mul (tilt_mass hη J) hv (reserve_pos _ _).le (by positivity)
  have hn := Nat.cast_nonneg (α := ℝ) J.card
  have hl := mul_le_mul_of_nonneg_left hs hn
  unfold budget raised
  rw [← mul_sum,hr]
  field_simp
  linarith [mul_nonneg hn hp.le,mul_nonneg (mul_nonneg hη.le hp.le)
    (Nat.cast_nonneg (α := ℝ) m)]

theorem discounted_sum (hm : 0 < m) (s : Estimate z c r H E) (u : Assign m)
    (D : Symbol m → ℝ) (hD : ∀ a, 1 ≤ D a * 1.01)
    (he : ∀ a, ‖(force H (u a) (permMatrix z)).permanent‖ ≤ D a * E)
    (hp : ∀ p ∈ P, pad hk p ∈ allowed H)
    (hη : 0 < η) (hu : η ≤ 1) (J : Finset (Fin m))
    (hj : ∀ p ∈ P, frequent η (pad hk p) = J) :
    ∑ p ∈ P, massSq (fixedVector hk H u z c) p ≤
      (E^(m^2))^2 * ((∏ a, D a)^2 * exp (-(J.card:ℝ) * (cutoff η * (m:ℝ)^2))) *
        exp (2 * budget z (unpaid H r) (raised η J) H.card * (m:ℝ)^2) := by
  have hq := fun i ↦ (raised_bounds hη hu J i).1
  have ht := fun i ↦ (raised_bounds hη hu J i).2
  let T := (∏ a, D a)^2 * exp (-(J.card:ℝ) * (cutoff η * (m:ℝ)^2))
  have hT : 0 ≤ T := by unfold T; positivity
  have h (p) (h : p ∈ P) : massSq (fixedVector hk H u z c) p ≤
      (E^(m^2))^2 * T * ∏ a, Pinning.bill z (unpaid H r) (raised η J) H.card
        (Network.active (pad hk p) a) := by
    apply discounted_energy hm s u (hp p h) hq hT
      (fun a ↦ D a * 1.01^(Network.active (pad hk p) a).card)
    · intro a
      rcases (Network.active (pad hk p) a).eq_empty_or_nonempty with ha|ha
      · exact .inr ⟨ha,by simpa [ha] using he a⟩
      left
      have hd : 0 ≤ D a := by linarith [hD a]
      exact (hD a).trans (mul_le_mul_of_nonneg_left
        (le_self_pow₀ (by norm_num) (card_pos.mpr ha).ne') hd)
    have hw := tilted_rows hm hη (mem_filter.mp (hp p h)).2.1
    rw [hj p h] at hw
    apply (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,sum_active,mul_pow,
      pow_right_comm _ _ 2,markCount,← prod_pow_eq_pow_sum]
    unfold T raised
    simp_rw [mul_left_comm Masking.rebate ((1.01:ℝ)^2),mul_pow,prod_mul_distrib]
    ring
  apply (sum_le_sum h).trans
  rw [← mul_sum,← sum_image (f := fun p ↦ ∏ a, Pinning.bill z (unpaid H r)
    (raised η J) H.card (Network.active p a)) (pad_injective hk).injOn]
  exact mul_le_mul_of_nonneg_left (bill_masks hm (unpaid_nn H s.nonneg) hq ht z H.card _)
    (mul_nonneg (sq_nonneg _) hT)

theorem discounted_joint (hm : 0 < m) (s : Estimate z c r H E) (u : Assign m)
    (D : Symbol m → ℝ) (hD : ∀ a, 1 ≤ D a * 1.01)
    (he : ∀ a, ‖(force H (u a) (permMatrix z)).permanent‖ ≤ D a * E)
    (hp : ∀ p ∈ P, pad hk p ∈ allowed H)
    (hη : 0 < η) (hu : η ≤ 1) (hr : ∑ i, unpaid H r i = 0)
    (hv : reserve z (1+H.card) ≤ V) (hs : V ≤ cutoff η * m) :
    size P (fixedVector hk H u z c) ≤
      (∏ a, D a) * (E^(m^2) * exp (m + (η * V) * (m:ℝ)^2)) := by
  have := s.pos
  have hd : 0 ≤ ∏ a, D a := prod_nonneg fun a _ ↦ by linarith [hD a]
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,← sum_fiberwise P (fun p ↦ frequent η (pad hk p))]
  apply le_trans (b := ∑ _J : Finset (Fin m),
      ((∏ a, D a) * (E^(m^2) * exp ((η * V) * (m:ℝ)^2)))^2)
  · apply sum_le_sum
    intro J _
    apply (discounted_sum hm s u D hD he (fun p h ↦ hp p (mem_filter.mp h).1)
      hη hu J (fun _ h ↦ (mem_filter.mp h).2)).trans
    rw [mul_assoc, mul_assoc,← exp_add,mul_left_comm _ ((∏ a, D a)^2),
      mul_pow,mul_pow,← exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (raised_budget hm hη J hr hv hs) (sq_nonneg (m:ℝ))]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,exp_add]
  have hh : (2:ℝ)^m ≤ exp m ^ 2 := by
    rw [← exp_nat_mul]
    push_cast
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 2]) _
  apply (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq
  ring

end
end
end Sudoku.Rect.Stack
