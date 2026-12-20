module

public import Sudoku.RectanglePool
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A small positive number of exposed rows -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Filter Network Network.Masking Pinning
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {c η : ℝ}

theorem mass_balance : ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    Mesh.mass m ^ (k*m) ≤ prob m k h * exp (6*m) := by
  filter_upwards [relative_range,eventually_ge_atTop 2] with m hr hm k h hh hp hk
  have he := (hr k h hh hp hk).1
  have hc := comparison_pos m k h
  rw [relative,le_div_iff₀ (by positivity)] at he
  apply (comparison_bounds hh (by omega : k < m)).1.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← mul_assoc (1/2:ℝ),mul_comm (1/2:ℝ),mul_assoc,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have ht : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 3 * (m:ℝ)^3 ≤ 1/2 * exp (2 + (3:ℕ)*m) := by
    rw [exp_add,exp_nat_mul]
    rw [show 3 * (m:ℝ)^3 = 1/2 * (6 * (m:ℝ)^3) by ring]
    have hs : (6:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith [Real.exp_one_gt_d9]
    gcongr
    linarith [add_one_le_exp m]
  apply hl.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  push_cast
  linarith [correction_lower hh hk]

theorem transform_orders (hh : h < m) (hk : k < m) (f : Placement m h)
    (W : Weight m k) (P : Finset (Marks m k)) (ζ : ℂ)
    (a : (Index m k → Fin q) → Centre m k) (A : (Index m k → Fin q) → ℝ)
    {B : ℝ} (ha : ∀ w, size P (∑ σ, atPhase (permuted f σ) W (phase ζ w) (a w)) ≤
        Fintype.card (BoxOrder m h) * ((multiplicity m k h:ℝ) * A w))
    (hb : (∑ w, A w) / (q:ℝ)^Fintype.card (Index m k) ≤ prob m k h * B) :
    ∑ p ∈ P, massSq (transform f W ζ a) p ≤ B^2 := by
  let _ : NeZero m := ⟨(Nat.zero_lt_of_lt hh).ne'⟩
  have hu : 0 < (U m k h:ℝ) := Nat.cast_pos.mpr (U_pos hh.le hk.le (.inr hk))
  have ho : 0 < (Fintype.card (BoxOrder m h):ℝ) := by positivity
  rw [← size_sq]
  apply pow_le_pow_left₀ (show 0 ≤ size P (transform f W ζ a) from sqrt_nonneg _)
  simp only [transform,size_smul,norm_inv,norm_pow,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (size_sum _ _ _) (by positivity)) (by positivity))
      (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_le_sum fun w _ ↦ ha w) (by positivity))
      (by positivity)) (by positivity)).trans
  rw [← mul_sum,← mul_sum,← div_eq_inv_mul _ ((q:ℝ)^Fintype.card (Index m k)),mul_div_assoc,mul_div_assoc,
    mul_left_comm (U m k h:ℝ)⁻¹,inv_mul_cancel_left₀ ho.ne',inv_mul_le_iff₀ hu]
  rw [U_prob hh.le hk,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

theorem transform_estimate (hh : h < m) (hk : k < m) (f : Placement m h)
    (W : Weight m k) (P : Finset (Marks m k)) (ζ : ℂ)
    (a : (Index m k → Fin q) → Centre m k) (A : (Index m k → Fin q) → ℝ)
    {B : ℝ} (ha : ∀ w (g : Placement m h),
      size P (atPhase g W (phase ζ w) (a w)) ≤ Fintype.card (Draw g k) * A w)
    (hb : (∑ w, A w) / (q:ℝ)^Fintype.card (Index m k) ≤ prob m k h * B) :
    ∑ p ∈ P, massSq (transform f W ζ a) p ≤ B^2 := by
  refine transform_orders hh hk f W P ζ a A (fun w ↦ ?_) hb
  apply (size_sum _ _ _).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul,draw_card] using
    sum_le_sum (s := univ) fun σ _ ↦ ha w (permuted f σ)

theorem few_raw (hη : 0 < η) (hu : η ≤ 1/4096) :
    ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
      ∀ (f : Placement m h) (b : Fin k → Bool), 1 ≤ (pinned b).card →
      ((pinned b).card:ℝ) ≤ η*m → ((pinned b).card:ℝ) ≤ radius η / 40 * m →
      exposedCost f b ≤ exp (48 * η * (pinned b).card * (m:ℝ)^2) := by
  have hr := radius_pos hη
  filter_upwards [projection_pool hη,mass_balance,eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/η)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100080/radius η))]
    with m ht hc hm hm' hm'' k h hh hp hk f b hn hb hb'
  have hm0 : 0 < m := by omega
  have hkm : k < m := by omega
  have h1 : (1:ℝ) ≤ (pinned b).card := by exact_mod_cast hn
  have h2 : 2*((pinned b).card+1) ≤ m := by
    exact_mod_cast (show 2*(((pinned b).card:ℝ)+1) ≤ m by
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) m)])
  have hl : 20 * ((((pinned b).card+1:ℕ):ℝ)+1) + 50000 ≤ radius η * m := by
    push_cast
    linarith [(div_le_iff₀ hr).mp hm'']
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((m^4 : ℕ) : ℂ))
  have hz : IsPrimitiveRoot ζ (m^4) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hq : m^2 < m^4 := Nat.pow_lt_pow_right (by omega) (by decide)
  obtain ⟨d,hd⟩ := slot_onto hkm (slotMap hkm.le) none
  rw [show 48 * η * ((pinned b).card:ℝ) * (m:ℝ)^2 =
    ((2:ℕ):ℝ) * (24 * η * (pinned b).card * (m:ℝ)^2) by push_cast; ring,exp_nat_mul]
  apply exposed_fourier hz hq
  intro y
  choose a ha using fun w : Index m k → Fin (m^4) ↦ pin_frequency (h := h) hm0 hd b h2
    (w := phase ζ w) (fun e ↦ by simp [phase,hz.norm'_eq_one (by positivity)]) hη hu hl
  refine ⟨a,transform_estimate hh hkm f _ _ ζ a
    (fun w ↦ exp (Pinning.charge η m ((pinned b).card+1)) *
      pool η (unfoldRows (slotMap hkm.le) (phase ζ w)))
    (fun w g ↦ by rw [← mul_assoc]; exact ha w g y) ?_⟩
  rw [← mul_sum,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (ht ζ hz k _) (exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc k h hh hp hk)
    (exp_pos _).le) (exp_pos _).le).trans
  have hpr : 0 ≤ prob m k h := by rw [prob,dite_eq_left hh.le]; dsimp; positivity
  rw [mul_assoc,mul_left_comm,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hpr
  rw [exp_le_exp,Pinning.charge]
  push_cast
  have ht' := (div_le_iff₀' hη).mp hm'
  have hs : (((pinned b).card:ℝ)+1)^2 ≤ 4 * (pinned b).card * (η*m) := by
    nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (pinned b).card)]
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ η*(m:ℝ)^2)]

theorem few : FewEstimate := by
  intro c hc
  let η := min (c/96) (1/4096)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨min η (radius η/40),lt_min hη (by have := radius_pos hη; positivity),?_⟩
  filter_upwards [few_raw hη (min_le_right _ _),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/c))]
    with m ht hm k h hh hp hk f b hn hb
  rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg _),lt_min_iff] at hb
  apply (mul_le_mul_of_nonneg_left (ht k h hh hp hk f b hn hb.1.le hb.2.le)
    (by unfold discount; positivity)).trans
  rw [discount,← exp_nat_mul,← exp_add,exp_le_exp]
  have he : η ≤ c/96 := min_le_left _ _
  have h1 : (1:ℝ) ≤ (pinned b).card := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ((pinned b).card:ℝ)*m^2),
    mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ c*(m:ℝ)^2),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hm) (Nat.cast_nonneg (α := ℝ) m)]

theorem statement_of_degree (ha : DegreeEstimate) : Statement :=
  statement_of_sparse_tails ha few

end
end
end Sudoku.Rect.Stack
