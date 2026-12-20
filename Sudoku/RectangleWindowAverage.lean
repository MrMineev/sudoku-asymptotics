module

public import Sudoku.RectangleDiscount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging a one-column exception over the unused slot -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Pinning
open scoped Classical
noncomputable section
variable {m k h : ℕ} {hk : k ≤ m} {d : Fin m} {z : Array m k} {B : ℝ}

def gain : ℝ := 1/10^31
def discount (l j : Fin m) := if j = l then (1:ℝ) else 1-gain

theorem discount_nn (l j : Fin m) : 0 ≤ discount l j := by
  unfold discount gain; split <;> norm_num

theorem discount_avg (hm : 2 ≤ m) (hh : h < m) (f : Placement m h) (l : Fin m)
    (w : Symbol m → Fin m → ℂ) (hw : ∀ s, ∑ j, ‖w s j‖ = 1)
    (hu : ∀ s j, permits f s j → ‖w s j‖ ≤ (m:ℝ)⁻¹) :
    (∑ j : Symbol m → Fin m, (∏ s, ‖w s (j s)‖) * ∏ s, discount l (j s)) ≤
      exp (-(gain/4)*(m:ℝ)^2) := by
  have hb (s) : ∑ j, ‖w s j‖ * discount l j ≤
      if permits f s l then exp (-(gain/2)) else 1 := by
    split
    next h =>
      have ht : ‖w s l‖ ≤ 1/2 :=
        (hu s l h).trans (by rw [← one_div]; gcongr; exact_mod_cast hm)
      have he (j) : ‖w s j‖ * discount l j =
          ‖w s j‖ * (1-gain) + if j = l then ‖w s j‖ * gain else 0 := by
        unfold discount; split <;> ring
      simp_rw [he]
      rw [sum_add_distrib,← sum_mul,hw,sum_ite_eq',ite_eq_left (mem_univ l)]
      apply le_trans _ (add_one_le_exp _)
      unfold gain; linarith
    next =>
      apply le_trans _ (hw s).le
      exact sum_le_sum fun j _ ↦ mul_le_of_le_one_right (norm_nonneg _)
        (by unfold discount gain; split <;> norm_num)
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s j ↦ ‖w s j‖ * discount l j)]
  apply (prod_le_prod₀ (fun s _ ↦ sum_nonneg fun j _ ↦
    mul_nonneg (norm_nonneg _) (discount_nn l j)) (fun s _ ↦ hb s)).trans
  have ha := available f l
  rw [sum_boole,Nat.cast_id] at ha
  rw [← prod_filter,prod_const,ha,← exp_nat_mul,exp_le_exp,
    Nat.cast_sub (by nlinarith),Nat.cast_pow]
  have ht : (h:ℝ) * 2 ≤ (m:ℝ)^2 := by exact_mod_cast (show h * 2 ≤ m^2 by nlinarith)
  unfold gain; linarith

theorem discounted_phase (hm : 2 ≤ m) (hh : h < m) (hd : slot (slotMap hk) d = none)
    (f : Placement m h) (hz : ∀ e, ‖z e‖ = 1) (c : Centres m) (l : Fin m)
    (P : Finset (Marks m k)) (hB : 0 ≤ B)
    (hb : ∀ u, size P (fixedVector hk {d} u (unfoldRows (slotMap hk) z) c) ≤
      (∏ s, discount l (u s d)) * B)
    (ht : exp (-(gain/4)*(m:ℝ)^2) * B ≤
      ((m-1).factorial:ℝ)^(m^2) * allowancePool (unfoldRows (slotMap hk) z)) :
    DegreePhase f hk z P := by
  have := words_nonempty m
  let y : Labels m k := fun _ ↦ Classical.arbitrary _
  let A := ((m-1).factorial:ℝ)^(m^2) * allowancePool (unfoldRows (slotMap hk) z)
  have hu (g : Placement m h) :
      size P (atPhase g 1 z (pulled hk c)) ≤
        (Fintype.card (Draw g k) : ℝ) / ((m-1).factorial:ℝ)^(m^2) * A := by
    suffices H : ∀ w : Symbol m → Fin m → ℂ, (∀ s, ∑ j, ‖w s j‖ = 1) →
        (∀ s j, permits g s j → ‖w s j‖ ≤ (m:ℝ)⁻¹) →
        ∑ j, (∏ s, ‖w s (j s)‖) * size P (fixedVector hk {d}
          (fill hk y j) (unfoldRows (slotMap hk) z) c) ≤ A by
      simpa [no_pins,pinned] using weighted_pin_size hd (fun _ ↦ false) g y hz c P A
        (by simpa [fixedRows,pinned] using H)
    intro w hw he
    apply (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hb (fill hk y j))
      (prod_nonneg fun s _ ↦ norm_nonneg (w s (j s)))).trans
    simp only [fill,hd,Option.elim_none,← mul_assoc,← sum_mul]
    exact (mul_le_mul_of_nonneg_right (discount_avg hm hh g l w hw he) hB).trans ht
  refine ⟨pulled hk c,(size_sum _ _ _).trans ?_⟩
  apply (sum_le_sum fun σ _ ↦ hu (permuted f σ)).trans_eq
  simp only [A,draw_card,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,div_mul_cancel₀
    _ (by positivity : ((m-1).factorial:ℝ)^(m^2) ≠ 0)]

end
end
end Sudoku.Rect.Stack
