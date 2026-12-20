module

public import Sudoku.RectangleObservables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common lower cutoff for the unequal available permanents -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Filter
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {ζ : ℂ}

def base (m : ℕ) := (Mesh.mass m * exp (-20))^4

def clipped (f : Placement m h) (z : Array m k) :=
  ∏ s, max ‖factor f s z‖ (base m)

def decay (m : ℕ) := exp (-(m:ℝ)*Mesh.growth m/16384)

theorem scaled_unit (hm : 0 < m) : Mesh.mass m * exp (-20) ≤ 1 :=
  (mul_le_of_le_one_right (Mesh.mass_pos hm).le
    (exp_le_one_iff.mpr (by norm_num : (-20:ℝ) ≤ 0))).trans (mass_unit m)

theorem base_unit (hm : 0 < m) : base m ≤ 1 :=
  pow_le_one₀ (mul_nonneg (Mesh.mass_pos hm).le (exp_pos _).le) (scaled_unit hm)

theorem base_cost (hm : 0 < m) : 1 ≤ base m * exp (88+4*log m) := by
  rw [show (88:ℝ)+4*log m = (↑(4:ℕ):ℝ)*(22+log m) by push_cast; ring,
    exp_nat_mul,base,← mul_pow,mul_assoc,← exp_add,show (-20:ℝ)+(22+log m) = 2+log m by ring,
    exp_add,exp_log (by positivity)]
  apply one_le_pow₀
  apply (Mesh.mass_lower hm).trans
  rw [mul_comm _ (Mesh.mass m)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith [add_one_le_exp 2] : 3 ≤ exp 2) (Nat.cast_nonneg _)) (Mesh.mass_pos hm).le

theorem base_small (hm : 4 ≤ m) (hg : 10^16 ≤ Mesh.growth m) (hh : h < m) (hk : k < m) :
    base m^((m-1)^2) ≤ comparison m k h * decay m := by
  have hp : 0 < m := by omega
  have hμ := Mesh.mass_pos hp
  have hc : Fintype.card (Index m k) ≤ m^2 := by
    simp only [Index,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,sq]
    exact Nat.mul_le_mul_right _ hk
  have hs : m^2 ≤ 4*(m-1)^2 := by
    rw [show 4*(m-1)^2 = (2*(m-1))^2 by ring]
    exact Nat.pow_le_pow_left (by omega) _
  have hu := scale_bound hm hh hk
  rw [mul_pow] at hu
  have ha : Mesh.mass m ^ (m^2) ≤ comparison m k h * exp (12*(m:ℝ)^2) :=
    (pow_le_pow_of_le_one hμ.le (mass_unit _) hc).trans
      ((le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (one_le_exp (by norm_num : (0:ℝ) ≤ 8)))).trans hu)
  rw [base,← pow_mul]
  apply (pow_le_pow_of_le_one (by positivity) (scaled_unit hp) hs).trans
  rw [mul_pow,← exp_nat_mul,Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans
  rw [mul_assoc,← exp_add,decay]
  apply mul_le_mul_of_nonneg_left _ (comparison_pos _ _ _).le
  rw [exp_le_exp]
  have hl : Mesh.growth m ≤ m :=
    (le_self_pow₀ (by linarith : 1 ≤ Mesh.growth m) (by decide : 20 ≠ 0)).trans_eq
      (Mesh.growth_pow m)
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m)]

theorem clipped_outer : ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → k+1 < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^6) → ∀ f : Placement m h,
      average ζ (m^6) ((region m k)ᶜ.indicator (clipped f)) ≤
        2 * (comparison m k h * decay m) := by
  filter_upwards [view_tail_sum,Mesh.growth_large,eventually_ge_atTop 10]
    with m hv hl hm k h hh hk ζ hz f
  have hp : 0 < m := by omega
  obtain ⟨b,_⟩ := generating_permanents (by omega : k < m) f (1 : Array m k)
  obtain ⟨hK,hL,_⟩ := threshold_bounds hm hl.1
  have he (w : Index m k → Fin (m^6)) :
      (region m k)ᶜ.indicator (clipped f) (phase ζ w) ≤
        base m^((m-1)^2) + ∑ s, viewTail b (smallRadius m) (threshold m) (phase ζ w) s :=
    outer_floor hh hk (fun e ↦ by simp [phase,hz.norm'_eq_one (by positivity)])
      hK hL (by unfold smallRadius; linarith) b (by unfold base; positivity) (base_unit hp)
  rw [average,two_mul]
  apply (div_le_div_of_nonneg_right (sum_le_sum fun w _ ↦ he w) (by positivity)).trans
  rw [sum_add_distrib,add_div]
  apply add_le_add _ (hv k h hh hk ζ hz f b)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  exact base_small (by omega) hl.1 hh (by omega)

def total (p : Marks m k) := ∑ i, (p i).card

theorem marked_clipped (hm : 0 < m) (hk : k < m) (f : Placement m h)
    (z : Array m k) (hz : ∀ e, ‖z e‖ = 1) (p : Marks m k) (y : Labels m k) :
    ‖markedFactors f z (insertions (fun _ ↦ false) y 0 p y)‖ ≤
      clipped f z * exp (88+4*log m)^total p := by
  obtain ⟨a,_⟩ := generating_permanents hk f z
  let L := insertions (fun _ ↦ false) y (0 : Centre m k) p y
  let t (s : Symbol m) := (univ.filter fun i ↦ s ∈ p i).card
  have he : total p = ∑ s, t s := by
    simp only [t,card_filter]
    rw [sum_comm]
    simp [total]
  rw [he,← prod_pow_eq_pow_sum,clipped,← prod_mul_distrib,markedFactors,norm_prod]
  apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro s _
  by_cases hs : t s = 0
  · have hu (i) : s ∉ p i := fun hi ↦
      (card_pos.mpr (show (univ.filter fun j ↦ s ∈ p j).Nonempty from
        ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)).ne' hs
    have ht : modify z (L s) = z := by
      funext e; rcases e with ⟨_|i,j⟩ <;> simp [modify,L,insertions,hu]
    rw [hs,pow_zero,mul_one]
    change ‖factor _ _ (modify z (L s))‖ ≤ _
    rw [ht]
    exact le_max_left _ _
  have ht (e) : ‖modify z (L s) e‖ ≤ 1 := by
    rcases e with ⟨_|i,j⟩
    · exact (hz _).le
    simp only [modify,norm_mul,hz,one_mul,L,insertions,Bool.false_eq_true,ite_false,
      Pi.zero_apply,sub_zero]
    split_ifs <;> simp
  have ha : ‖factor f s (modify z (L s))‖ ≤ 1 := by
    unfold factor
    have : Nonempty (Fin k ↪ Allowed f s) := ⟨a s⟩
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _ : Fin k ↪ Allowed f s, (1:ℝ)) _ (by simp)
    apply sum_le_sum
    intro r _
    rw [monomial,norm_prod]
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun e _ ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ht e)
  apply ha.trans
  apply (base_cost hm).trans
  apply mul_le_mul (le_max_right _ _) _ (exp_pos _).le (le_max_of_le_left (norm_nonneg _))
  have hl := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  exact le_self_pow₀ (one_le_exp (by linarith)) hs

end
end
end Sudoku.Rect.Stack
