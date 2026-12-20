module

public import Sudoku.RectangleFixedEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single best minor for all partial-stack symbol alphabets -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Network.Masking Real Pinning Mesh
open scoped Classical
noncomputable section
variable {m n k h : ℕ} {hk : k ≤ m} {H : Finset (Fin m)} {z : Cell m → ℂ}
  {η : ℝ} {P : Finset (Marks m k)} {u v : Fin n ↪ Fin m}

theorem fixed_frequency (hm : 0 < m) (hh : 2*H.card ≤ m) (s : Best H z u v)
    (hz : ∀ e, ‖z e‖ = 1) (hη : 0 < η) (hu : η ≤ 1)
    (hb : 20 * ((H.card:ℝ)+1) + 50000 ≤ radius η * m)
    (hp : ∀ p ∈ P, pad hk p ∈ allowed H) :
    ∃ c : Centres m, ∀ y : Assign m,
      size P (fixedVector hk H y z c) ≤
        ((m-H.card).factorial * score H z u v)^(m^2) *
          exp (m + toll η H.card (m-H.card-n) (Masking.decay (Pinning.block z u v)) * (m:ℝ)^2) := by
  obtain ⟨a,b,ha,hb',hd⟩ := block_gauge hz u v
  let w := Sudoku.rescale z a b
  have hw (e) : ‖w e‖ = 1 := by simp [w,Sudoku.rescale,hz,ha,hb']
  have sw : Best H w u v := s.rescale ha hb'
  have he : score H w u v = score H z u v := by
    have he' : Pinning.block w u v = Sudoku.rescale (Pinning.block z u v) (a ∘ u) (b ∘ v) := rfl
    simp [score,he',modulus,permanent_rescale,norm_prod,Function.comp,ha,hb']
  let d := m-H.card-n
  let D := Masking.decay (Pinning.block z u v)
  let V := 512 * D + 10 * (H.card + (d:ℝ) + 1)
  have hn := s.size
  have heq : ((m-n:ℕ):ℝ) = H.card + (d:ℝ) := by
    exact_mod_cast (show m-n = H.card + d by unfold d; omega)
  have heq' : (m:ℝ) = n + ((H.card:ℝ) + d) := by
    exact_mod_cast (show m = n + (H.card + d) by unfold d; omega)
  have hD : 0 ≤ D := decay_nn _
  have hm' : (0:ℝ) < m := by positivity
  have hd' : deviation (Pinning.block w u v) ≤ 512 * D + 1 := hd
  have hv : reserve w (1+H.card) ≤ V := by
    have hh' := extend_deviation hm hw hd'
    rw [heq] at hh'
    unfold reserve V
    push_cast
    linarith
  have hs : 0 < score H z u v := mul_pos (exp_pos _) s.pos
  by_cases h : V ≤ radius η * m
  · have ht := h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm'.le)
    unfold V at ht
    have hnm : 4*m ≤ 5*n := by
      exact_mod_cast (show 4*(m:ℝ) ≤ 5*n by linarith)
    have hsmall : deviation (Pinning.block w u v) ≤ n / 16 := by linarith
    have hc := exact_estimate hm hh sw hw (by omega) hnm hsmall
    refine ⟨exactOn u w,fun y ↦ ?_⟩
    rw [← fixed_rescale hk H y z _ ha hb']
    have ht' := fixed_joint hm hc y hp hη hu (deleted_sum sw).le hv
      (h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm'.le))
    rw [he] at ht'
    apply ht'.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change (η * V + 3*d) / 10^10 ≤ toll η H.card d D
    unfold V toll excess
    split <;> nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) H.card),
      mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) d)]
  refine ⟨linearCentre w,fun y ↦ ?_⟩
  rw [← fixed_rescale hk H y z _ ha hb']
  have hr : ∑ i, unpaid H (rowError w) i ≤ V * m := by
    apply le_trans (b := ∑ i, rowError w i)
    · apply sum_le_sum
      intro i _
      unfold unpaid
      split
      · exact rowError_nn _ _
      exact le_rfl
    apply (div_le_iff₀ hm').mp
    change deviation w ≤ V
    unfold reserve at hv
    linarith [Nat.cast_nonneg (α := ℝ) (1+H.card)]
  have ht := fixed_coarse hm (linear_estimate hm hh sw hw) y hp hr hv
  rw [he] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  apply le_add_of_nonneg_of_le hm'.le
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change (V + 3 * V) / 10^10 ≤ toll η H.card d D
  have hx := hb.trans (le_of_not_ge h)
  unfold V at hx ⊢
  unfold toll excess
  split <;> linarith [mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) H.card)]

theorem fixed_density (hm : 0 < m) {b : ℕ} (hb : 2*(b+1) ≤ m) :
    (Fintype.card (X m):ℝ)^b / ((m-1).factorial:ℝ)^(m^2) *
      ((m-(b+1)).factorial:ℝ)^(m^2) ≤ exp (2 * ((b+1:ℕ):ℝ)^2 * m) := by
  have hw : (Fintype.card (X m):ℝ) ≤ (m:ℝ)^(m^2) := by
    exact_mod_cast (show Fintype.card (X m) ≤ m^(m^2) by
      simpa [Word,Symbol] using Fintype.card_subtype_le (Balanced (m := m)))
  have ht := factorial_cost hm hb
  rw [pow_succ',show (m.factorial:ℝ) = m * ((m-1).factorial:ℝ) by
    exact_mod_cast (show m.factorial = m*(m-1).factorial by
      cases m with
      | zero => contradiction
      | succ n => exact Nat.factorial_succ n),mul_assoc (m:ℝ),mul_assoc (m:ℝ)] at ht
  have hl := le_of_mul_le_mul_left ht (by positivity : (0:ℝ) < m)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw b) (by positivity)).trans
  rw [pow_right_comm (m:ℝ),← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) hl (m^2)).trans_eq
  rw [mul_pow,← exp_nat_mul,Nat.cast_pow,mul_comm]
  congr 2
  field_simp

theorem pin_frequency (hm : 0 < m) {d : Fin m} (hd : slot (slotMap hk) d = none)
    (b : Fin k → Bool) (hh : 2*((pinned b).card+1) ≤ m)
    {w : Array m k} (hw : ∀ e, ‖w e‖ = 1) (hη : 0 < η) (hu : η ≤ 1/4096)
    (hb : 20 * ((((pinned b).card+1:ℕ):ℝ)+1) + 50000 ≤ radius η * m) :
    ∃ c : Centre m k, ∀ (f : Placement m h) (y : Labels m k),
      size (admissibleMarks m b) (atPhase f (pinWeight b y) w c) ≤
        (Fintype.card (Draw f k) : ℝ) * exp (Pinning.charge η m ((pinned b).card+1)) *
          pool η (unfoldRows (slotMap hk) w) := by
  let H := fixedRows hk d b
  let Z := unfoldRows (slotMap hk) w
  have he : H.card = (pinned b).card+1 := fixed_card hd b
  have hz (e) : ‖Z e‖ = 1 := hw _
  obtain ⟨n,u,v,s⟩ := best_exists H Z
  obtain ⟨c,hc⟩ := fixed_frequency hm (he.symm ▸ hh) s hz hη (by linarith)
    (by rw [he]; exact hb) (fun p hp ↦ fixed_allowed hd (b := b) hp)
  have hn := s.size
  have hnm : n ≤ m := by omega
  let W := Pinning.block Z u v
  have hp : 0 ≤ modulus W := s.pos.le
  have hs : 0 ≤ score H Z u v := mul_nonneg (exp_pos _).le hp
  refine ⟨pulled hk c,fun f y ↦ (pin_size hd b f y hw c _ _ hc).trans ?_⟩
  rw [mul_pow _ (score H Z u v),← mul_assoc,← mul_assoc, mul_div_assoc,
    mul_assoc _ (_ / _)]
  have ht := fixed_density hm hh
  rw [← he] at ht
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) (pow_nonneg hs _)) (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_pool η Z u v hnm) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (lifted_nn W) (lifted_le (fun e ↦ hz (u e.1,v e.2)))
      (by gcongr : n^2 ≤ m^2)) (exp_pos _).le) (by positivity))
  have hx : exp (2 * (H.card:ℝ)^2 * m) * exp (-((m-H.card-n:ℕ):ℝ)/2048)^(m^2) *
      exp (m + toll η H.card (m-H.card-n) (Masking.decay W) * (m:ℝ)^2) ≤
      exp (Pinning.charge η m H.card) * Pinning.penalty η m n *
        exp (excess (Masking.decay W))^(m^2) := by
    rw [Pinning.penalty,show m-n = H.card+(m-H.card-n) by omega,← exp_nat_mul,← exp_nat_mul,
      ← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp,Pinning.charge,toll]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ((m-H.card-n:ℕ):ℝ) * (m:ℝ)^2)]
  rw [← he]
  unfold score lifted
  rw [mul_pow,mul_pow (modulus W)]
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left hx
    (show 0 ≤ (Fintype.card (Draw f k):ℝ) * modulus W ^ (m^2) by positivity)) _)
  · unfold W; exact le_of_eq (by ring)
  · unfold Pinning.penalty; exact le_of_eq (by ring)

end
end
end Sudoku.Rect.Stack
