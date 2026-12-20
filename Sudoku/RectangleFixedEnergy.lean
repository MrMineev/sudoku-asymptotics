module

public import Sudoku.RectangleFixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sum over light marks after pinning the high rows and the unused slot -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Network.Masking Network.Letters Real Pinning
open scoped Classical
noncomputable section
variable {m k : ℕ} {hk : k ≤ m} {H : Finset (Fin m)} {z : Cell m → ℂ}
  {c : Centres m} {r q : Fin m → ℝ} {E T R V η : ℝ} {P : Finset (Marks m k)}

theorem discounted_energy (hm : 0 < m) (s : Estimate z c r H E) (u : Assign m)
    {p : Marks m k} (hp : pad hk p ∈ allowed H) (hq : ∀ i, 0 ≤ q i) (ht : 0 ≤ T)
    (D : Symbol m → ℝ)
    (hd₀ : ∀ a, 1 ≤ D a ∨ (Network.active (pad hk p) a = ∅ ∧
      ‖(force H (u a) (permMatrix z)).permanent‖ ≤ D a * E))
    (hw : (∏ a, D a)^2 * ∏ i, rowWeight m (pad hk p i).card ≤
      T * ∏ i, (Masking.rebate * q i) ^ (pad hk p i).card) :
    massSq (fixedVector hk H u z c) p ≤
      (E^(m^2))^2 * T * ∏ a, Pinning.bill z (unpaid H r) q H.card
        (Network.active (pad hk p) a) := by
  let d : Fin m := ⟨0,hm⟩
  let I := Network.active (pad hk p)
  let f := fun a ↦ prize z ((I a).card+H.card) (H.image (u a))
  let B := fun a ↦ 500000 * reserve z ((I a).card+H.card)
  let A := fun a ↦ price z r H.card E (I a)
  let G := fun i ↦ (m * exp 1 * Masking.rebate * q i)
  have hd (a) : Disjoint H (I a) := by
    apply disjoint_left.mpr
    intro i hi h
    have he := (mem_filter.mp h).2
    rw [(mem_filter.mp hp).2.2 i hi] at he
    exact notMem_empty _ he
  have hg (x : Network.Labels m) :
      ‖∏ a, fixedFactor hk H u z c p (front hk x) a‖ ≤
      ((∏ a, D a) * ∏ a, A a) * factors (pad hk p) f (Letters.restrict d (pad hk p) x) := by
    rw [norm_prod]
    rw [factors,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    intro a _
    rcases hd₀ a with h|⟨h,he⟩
    case inr =>
      have hm' : markedMatrix z c ∅ (request hk (front hk x) a) = permMatrix z := by
        ext; simp [markedMatrix,permMatrix]
      simpa [fixedFactor,A,I,h,hm',Pinning.price,soloProduct,solos] using he
    rw [mul_assoc]
    apply (le_mul_of_one_le_left (norm_nonneg _) h).trans
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h)
    apply (forced_price hm s.phase s.centre (hd a) s.minors s.pos s.error s.nonneg
      (u a) (request hk (front hk x) a)).trans_eq
    congr 1
    apply solo_local
    intro i hi
    obtain ⟨j,rfl⟩ := active_range hk p a hi
    simp only [request,(slot_some _ _ j).mpr (rfl : slotMap hk j = slotMap hk j),
      Option.elim_some,Letters.restrict,trim,ite_eq_left (mem_filter.mp hi).2]
    rfl
  apply (padded_contraction hk d _ p (fun x ↦ ∏ a, fixedFactor hk H u z c p x a)
    (fun _ ↦ rfl) f (fun _ _ ↦ prize_nn _ _ _ _) B
    (fun a ↦ prize_mass hm z (I a).card H (u a)) _ hg).trans
  rw [mul_pow,mul_comm ((∏ a, D a)^2),mul_assoc,mul_left_comm ((∏ a, D a)^2),
    mul_left_comm ((∏ a, D a)^2)]
  have hw' : (m * exp 1)^total p * ((∏ a, D a)^2 * ∏ i, rowWeight m (pad hk p i).card) ≤
      T * ∏ a, ∏ i ∈ I a, G i := by
    apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (m * exp 1)^total p)).trans_eq
    rw [← pad_total hk,show I = Network.active (pad hk p) by rfl,by_symbol,markCount,
      ← prod_pow_eq_pow_sum,mul_left_comm,← prod_mul_distrib]
    simp only [G,← mul_pow,mul_assoc]
  have hB (a) : 0 ≤ B a := mul_nonneg (by norm_num) (reserve_pos _ _).le
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw'
    (prod_nonneg fun a _ ↦ pow_nonneg (mul_nonneg (by norm_num) (hB a)) _)) (sq_nonneg _)).trans
  have hb := prod_le_prod₀ (s := (univ : Finset (Symbol m))) (fun a _ ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg
      (pow_nonneg (mul_nonneg (by norm_num) (hB a)) _) (prod_nonneg fun i _ ↦
        show 0 ≤ G i by have := hq i; have := rebate_pos; unfold G; positivity)))
    (fun a _ ↦ price_charge hm z s.nonneg hq H.card E (I a))
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,prod_pow,pow_right_comm E] at hb
  rw [← omit_pins hp z r q]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb ht |>.trans_eq
    (show _ = (E^(m^2))^2 * T * ∏ a, Pinning.bill z r q H.card
      (Network.active (pad hk p) a) by unfold Pinning.bill I; ring))
  exact le_of_eq (by unfold A B G I; ring)

theorem fixed_energy (hm : 0 < m) (s : Estimate z c r H E) (u : Assign m)
    {p : Marks m k} (hp : pad hk p ∈ allowed H) (hq : ∀ i, 0 ≤ q i) (ht : 0 ≤ T)
    (hw : ∏ i, rowWeight m (pad hk p i).card ≤
      T * ∏ i, (Masking.rebate * q i) ^ (pad hk p i).card) :
    massSq (fixedVector hk H u z c) p ≤
      (E^(m^2))^2 * T * ∏ a, Pinning.bill z (unpaid H r) q H.card
        (Network.active (pad hk p) a) :=
  discounted_energy hm s u hp hq ht (fun _ ↦ 1) (fun _ ↦ .inl le_rfl) (by simpa using hw)

theorem fixed_sum (hm : 0 < m) (s : Estimate z c r H E) (u : Assign m)
    (hp : ∀ p ∈ P, pad hk p ∈ allowed H)
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, q i ≤ 3) (ht : 0 ≤ T)
    (hw : ∀ p ∈ P, ∏ i, rowWeight m (pad hk p i).card ≤
      T * ∏ i, (Masking.rebate * q i) ^ (pad hk p i).card) :
    ∑ p ∈ P, massSq (fixedVector hk H u z c) p ≤
      (E^(m^2))^2 * T * exp (2 * budget z (unpaid H r) q H.card * (m:ℝ)^2) := by
  apply (sum_le_sum fun p h ↦ fixed_energy hm s u (hp p h) hq ht (hw p h)).trans
  rw [← mul_sum,← sum_image (f := fun p ↦ ∏ a, Pinning.bill z (unpaid H r) q H.card
    (Network.active p a)) (pad_injective hk).injOn]
  exact mul_le_mul_of_nonneg_left (bill_masks hm (unpaid_nn H s.nonneg) hq hu z H.card _)
    (mul_nonneg (sq_nonneg _) ht)

theorem fixed_joint (hm : 0 < m) (s : Estimate z c r H E) (u : Assign m)
    (hp : ∀ p ∈ P, pad hk p ∈ allowed H)
    (hη : 0 < η) (hu : η ≤ 1) (hr : ∑ i, unpaid H r i ≤ R * m)
    (hv : reserve z (1+H.card) ≤ V) (hs : V ≤ cutoff η * m) :
    size P (fixedVector hk H u z c) ≤
      E^(m^2) * exp (m + ((η * V + 3 * R) / 10^10) * (m:ℝ)^2) := by
  have := s.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,← sum_fiberwise P (fun p ↦ frequent η (pad hk p))]
  apply le_trans (b := ∑ _J : Finset (Fin m),
      (E^(m^2) * exp (((η * V + 3 * R) / 10^10) * (m:ℝ)^2))^2)
  · apply sum_le_sum
    intro J _
    apply (fixed_sum hm s u (fun p h ↦ hp p (mem_filter.mp h).1)
      (fun i ↦ (tilt_bounds hη hu J i).1) (fun i ↦ (tilt_bounds hη hu J i).2)
      (exp_pos (-(J.card:ℝ) * (cutoff η * (m:ℝ)^2))).le (by
        intro p h
        rw [← (mem_filter.mp h).2]
        exact tilted_rows hm hη (mem_filter.mp (hp p (mem_filter.mp h).1)).2.1)).trans
    rw [mul_assoc,← exp_add,mul_pow _ (exp _),← exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (tilt_budget hm hη J hr hv hs) (sq_nonneg (m:ℝ))]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,exp_add]
  have hh : (2:ℝ)^m ≤ exp m ^ 2 := by
    rw [← exp_nat_mul]
    push_cast
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 2]) _
  apply (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq
  ring

theorem fixed_coarse (hm : 0 < m) (s : Estimate z c r H E) (u : Assign m)
    (hp : ∀ p ∈ P, pad hk p ∈ allowed H)
    (hr : ∑ i, unpaid H r i ≤ R * m) (hv : reserve z (1+H.card) ≤ V) :
    size P (fixedVector hk H u z c) ≤
      E^(m^2) * exp (((V + 3 * R) / 10^10) * (m:ℝ)^2) := by
  have := s.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq]
  apply (fixed_sum hm s u hp (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) zero_le_one
    (fun p h ↦ by simpa [markCount,prod_pow_eq_pow_sum] using
      limited_rows hm (mem_filter.mp (hp p h)).2.1)).trans
  rw [mul_one,mul_pow _ (exp _),← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp,Pinning.budget,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  push_cast
  rw [← mul_assoc 2 ((_ + _) / _) ((m:ℝ)^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  field_simp
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) m)]

end
end
end Sudoku.Rect.Stack
