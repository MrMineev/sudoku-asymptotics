module

public import Sudoku.RectanglePairEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Column variation after scaling and removal of the forbidden letter -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Mesh Real
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {s : Symbol m} {z : Array m k}
  {a : Line m k → ℂ} {L : ℝ}

theorem normalized_difference (x y D : Fin m → ℂ) (t : ℂ)
    (hx : ∑ i, x i = (m:ℂ)) (hy : ∑ i, y i = (m:ℂ)) (hb : ∀ i, ‖y i‖ ≤ 8)
    (hd : ∀ i, x i - y i = D i + t * y i) :
    ∑ i, ‖x i - y i‖ ≤ 9 * ∑ i, ‖D i‖ := by
  have he : t * (m:ℂ) = -(∑ i, D i) := by
    have ht := sum_congr (s₁ := univ) rfl (fun i _ ↦ hd i)
    rw [sum_sub_distrib,hx,hy,sub_self,sum_add_distrib,← mul_sum,hy] at ht
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ht.symm)
  have hv := norm_sum_le univ D
  rw [← norm_neg,← he,norm_mul,Complex.norm_natCast] at hv
  simp_rw [hd]
  apply (sum_le_sum fun i _ ↦ (norm_add_le _ _).trans
    (add_le_add le_rfl (show ‖t * y i‖ ≤ ‖t‖ * 8 by rw [norm_mul]; gcongr; exact hb i))).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem variation_gauge (b : Fin k ↪ Fin m) (ha : ∀ l, a l ≠ 0) (hu : ∀ l, ‖a l‖ ≤ 5/4)
    (hc : Centred (gauge a z) L) (hl : L ≤ 7) (u : Fin m) :
    Plan.variation (permMatrix (unfoldRows b (gauge a z))) u ≤
      18 * Plan.variation (permMatrix (unfoldRows b z)) u := by
  let x (v i : Fin m) := gauge a z (slot b i,v)
  have hx (v) : ∑ i, x v i = (m:ℂ) := by
    have ht : ∑ i, (x v i - 1) = 0 := by
      rw [sum_freq (slot b) (fun r ↦ gauge a z (r,v) - 1)]
      simp_rw [slot_count]
      exact hc.cols v
    rwa [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      sub_eq_zero] at ht
  unfold Plan.variation
  rw [sum_comm,sum_comm (f := fun i r ↦ ‖permMatrix (unfoldRows b z) u i -
    permMatrix (unfoldRows b z) r i‖),mul_sum]
  apply sum_le_sum
  intro v _
  let D (i) := (z (slot b i,u) - z (slot b i,v)) * a (.inl (slot b i)) * a (.inr u)
  have hd (i) : x u i - x v i = D i + (a (.inr u) / a (.inr v) - 1) * x v i := by
    simp only [x,D,gauge_apply]
    have := ha (.inr v)
    field_simp
    ring
  apply (normalized_difference _ _ _ _ (hx u) (hx v) (fun i ↦ entry_eight hc hl _) hd).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  unfold D
  rw [norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)) (hu _) (norm_nonneg _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 9)).trans
  change _ ≤ 18 * ‖z (slot b i,u) - z (slot b i,v)‖
  linarith [norm_nonneg (z (slot b i,u) - z (slot b i,v))]

theorem variation_view (b : Fin k ↪ Allowed f s) (e : Fin k ↪ Fin m)
    (z : Array m k) (i : Fin (Rect.size f s)) :
    Plan.variation (permMatrix (z ∘ view b)) i ≤
      Plan.variation (permMatrix (unfoldRows e z)) (number f s i).val := by
  let g (r : Option (Fin k)) (v : Fin m) := ‖z (r,(number f s i).val) - z (r,v)‖
  have ht (r) : freq (slot b) r ≤ freq (slot e) r := by
    cases r with
    | some j => rw [freq_slot,freq_slot]
    | none => rw [freq_none,freq_none,Fintype.card_fin,allowed_card]; split <;> omega
  change ∑ l, ∑ r, g (slot b (number f s l)) (number f s r).val ≤
    ∑ l, ∑ r, g (slot e l) r
  rw [Equiv.sum_comp (number f s) (fun j ↦ ∑ r, g (slot b j) (number f s r).val),
    sum_freq (slot b) (fun j ↦ ∑ r, g j (number f s r).val),
    sum_freq (slot e) (fun j ↦ ∑ r, g j r)]
  apply sum_le_sum
  intro j _
  apply mul_le_mul (Nat.cast_le.mpr (ht j)) _ (by unfold g; positivity) (by positivity)
  rw [Equiv.sum_comp (number f s) (fun r ↦ g j r.val),← permitted_sum f s (g j)]
  exact le_add_of_nonneg_right (by unfold g; positivity)

theorem unfolded_deviation (hg : 10^16 ≤ growth m)
    (hz : Disc (64 * radius m) (cutoff m) z) (b : Fin k ↪ Fin m) :
    deviation (unfoldRows b z) ≤ 4200 * growth m ^ 2 := by
  obtain ⟨F,hF,h₁,h₂⟩ := hz
  have hp : 0 < growth m := by linarith
  have hm : 0 < (m:ℝ) := by rw [← growth_pow]; positivity
  have ht : 1 ≤ growth m := by linarith
  have hk : (Rect.cost F : ℝ) ≤ 2 * growth m ^ 19 := by
    apply (Nat.cast_le.mpr hF).trans
    rw [cutoff,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ growth m ^ 19),one_le_pow₀ ht (n := 19)]
  have he (e) : ‖z e - 1‖^2 ≤ (64*radius m)^2 + if e ∈ F then 9 else 0 := by
    by_cases h : e ∈ F
    · rw [ite_eq_left h]
      have hu := norm_sub_le (z e) 1
      rw [norm_one] at hu
      nlinarith [norm_nonneg (z e - 1),h₂ e h,sq_nonneg (64*radius m)]
    rw [ite_eq_right h,add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (h₁ e h) 2
  have hu : ∑ i, ∑ j, (if (slot b i,j) ∈ F then (9:ℝ) else 0) = 9 * Rect.cost F := by
    rw [sum_freq (slot b) (fun r ↦ ∑ j, if (r,j) ∈ F then (9:ℝ) else 0),Rect.cost,Nat.cast_sum,
      ← univ_inter F,← filter_mem_eq_inter,sum_filter,Fintype.sum_prod_type]
    simp only [slot_count,mul_sum,mul_ite,mul_zero,mul_comm (9:ℝ),sum_mul,ite_mul,zero_mul,
      mem_filter,mem_univ,true_and]
  rw [deviation,div_le_iff₀ hm]
  apply (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ he (slot b i,j)).trans
  simp only [sum_add_distrib,hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [radius,← growth_pow]
  have hx : growth m ^ 20 * (growth m ^ 20 * (64 * (1/growth m^9))^2) =
      4096 * growth m^22 := by field_simp; norm_num
  rw [hx]
  linarith [pow_le_pow_right₀ ht (show 19 ≤ 22 by decide)]

end
end
end Sudoku.Rect.Stack
