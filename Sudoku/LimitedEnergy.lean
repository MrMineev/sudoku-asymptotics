module

public import Sudoku.LimitedMesh

/-! # Exponential decay up to a constant fraction of every row -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Real Filter
open scoped Classical
noncomputable section
variable {m q : ℕ}

def bulk (m L : ℕ) := univ.filter fun p : Mask m ↦ L ≤ markCount p ∧ limited p

theorem joint_mono {P Q : Finset (Mask m)} (h : P ⊆ Q) (f : Output m) :
    joint P f ≤ joint Q f :=
  sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦
    expect_nonneg fun _ _ ↦ sq_nonneg _))

theorem bulk_frame (L : ℕ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q)
    (c : Frequencies m q → Centres m) (S : Finset (Frequencies m q)) :
    √(∑ p ∈ bulk m L, markedEnergy p) ≤
      joint (bulk m L) (piece ζ c S) + joint (bulk m L) (piece ζ c Sᶜ) := by
  have he : piece ζ c S + piece ζ c Sᶜ = frameFourier ζ c := by
    rw [piece,piece,← smul_add,← smul_add,sum_add_sum_compl]
    rfl
  apply le_trans _ (joint_add _ _ _)
  rw [he,joint]
  apply sqrt_le_sqrt
  let D := univ.filter fun d : Degree m ↦ L ≤ ∑ i, (d i).val ∧
    ∀ i, limitFactor * (d i).val ≤ (m : ℝ)^2
  have hd (p) (hp : p ∈ bulk m L) : degrees p ∈ D :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
  rw [← sum_fiberwise_of_maps_to hd,← sum_fiberwise_of_maps_to hd (outputEnergy _)]
  apply sum_le_sum
  intro d hd'
  have hh : (bulk m L).filter (fun p ↦ degrees p = d) = masks d := by
    rw [masks_eq,bulk,filter_filter]
    apply filter_congr
    intro p _
    exact and_iff_right_of_imp fun h ↦ by subst d; exact (mem_filter.mp hd').2
  rw [hh]
  exact degree_fourier_bound hz hq c d

theorem bulk_window (hm : (threshold 80 + 1)^2 ≤ (m : ℝ)) (L : ℕ) :
    ∃ U : ℕ, threshold 80 * U ≤ (m : ℝ)^3 ∧ bulk m L ⊆ interval m L U := by
  let T := threshold 80
  have ht : 0 ≤ T := by unfold T threshold; positivity
  have ht' : 0 < T + 1 := by positivity
  let u := (m : ℝ)^3 / (T+1)
  refine ⟨⌊u⌋₊+1,?_,?_⟩
  · have hm' : (1:ℝ) ≤ m := by change (T+1)^2 ≤ _ at hm; nlinarith
    have hv : T ≤ u := by
      unfold u
      rw [le_div_iff₀ ht']
      change (T+1)^2 ≤ _ at hm
      exact (show T*(T+1) ≤ (m:ℝ) by nlinarith).trans
        (le_self_pow₀ hm' (by decide : 3 ≠ 0))
    rw [Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_left (add_le_add (Nat.floor_le (by unfold u; positivity))
      le_rfl) ht).trans
    rw [mul_add,mul_one]
    exact (add_le_add le_rfl hv).trans_eq (by
      rw [← add_one_mul]; unfold u; field_simp)
  intro p hp
  obtain ⟨hl,hr⟩ := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _,mem_Ico.mpr ⟨hl,Nat.lt_succ_of_le (Nat.le_floor ?_)⟩⟩
  unfold u
  rw [le_div_iff₀ ht',markCount,Nat.cast_sum,sum_mul]
  apply (sum_le_sum fun i _ ↦ show ((p i).card : ℝ) * (T+1) ≤ (m:ℝ)^2 by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans (hr i)).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem bulk_energy : ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, 100 * log m * m ≤ (L : ℝ) →
    ∑ p ∈ bulk m L, markedEnergy p ≤ exp (-(m : ℝ)) := by
  filter_upwards [large_piece,limited_piece,eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 1 (threshold 80))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((threshold 80+1)^2))]
    with m h₁ h₂ hm hlog hT L hl
  obtain ⟨hlog,hR⟩ := max_le_iff.mp (show max 1 (threshold 80) ≤ log m from hlog)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) m)
  have hL : 10 ≤ L := by exact_mod_cast (show (10 : ℝ) ≤ L by linarith)
  have ht : threshold 80 * m ≤ L := by
    linarith [mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨U,hu,hs⟩ := bulk_window hT L
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((m^4 : ℕ) : ℂ))
  have hz : IsPrimitiveRoot ζ (m^4) := Complex.isPrimitiveRoot_exp _ (by positivity)
  obtain ⟨c,hc⟩ := h₂ ζ hz
  let S := large m ζ 80
  let d := fun k ↦ if k ∈ S then marginal (phase ζ k) else c k
  have hd (k) (hk : k ∈ S) : d k = marginal (phase ζ k) := ite_eq_left hk
  have he : piece ζ d Sᶜ = piece ζ c Sᶜ := by
    unfold piece
    refine congrArg ((skeletonCount m : ℂ)⁻¹ • ·) ?_
    refine congrArg ((((m^4 : ℕ) : ℂ) ^ (m^2))⁻¹ • ·) ?_
    apply sum_congr rfl
    intro k hk
    rw [show d k = c k from ite_eq_right (mem_compl.mp hk)]
  have hb : √(∑ p ∈ bulk m L, markedEnergy p) ≤ exp (-(m : ℝ)/2) := by
    apply (bulk_frame L ζ hz (Nat.pow_lt_pow_right hm (by decide)) d S).trans
    rw [he]
    apply (add_le_add ((joint_mono hs _).trans (h₁ ζ hz 80 L U (by norm_num) hL hl ht hu d hd))
      (hc _ (fun _ h ↦ (mem_filter.mp h).2.2))).trans
    apply (add_le_add (exp_le_exp.mpr (show -(L : ℝ)/10 ≤ -(m : ℝ) by linarith))
      (exp_le_exp.mpr (show -(m : ℝ)^2 ≤ -(m : ℝ) by nlinarith))).trans
    rw [← two_mul,show -(m : ℝ)/2 = m/2 + -(m : ℝ) by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((m : ℝ)/2)]) (exp_pos _).le
  rw [sqrt_le_left (exp_pos _).le,← exp_nat_mul] at hb
  norm_num at hb
  exact hb.trans_eq (by congr 1; ring)

def remaining (m : ℕ) := ∑ p ∈ (bulk m (lower m))ᶜ, markedEnergy p

theorem W_remaining : ∀ᶠ m : ℕ in atTop, W m ≤ remaining m := by
  filter_upwards [bulk_energy] with m he
  have h := he (lower m) (Nat.le_ceil _)
  have hs := W_marked m
  rw [← sum_add_sum_compl (bulk m (lower m))] at hs
  unfold remaining
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m))]

theorem statement_of_remaining
    (h : Tendsto (fun m : ℕ ↦ remaining m / (m : ℝ)^2) atTop (nhds 0)) :
    SudokuTarget.Statement := by
  apply statement_of_subquadratic_W
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with m hm
    let _ : NeZero m := ⟨by omega⟩
    exact div_nonneg (W_nonneg m) (sq_nonneg _)
  filter_upwards [W_remaining] with m hm
  exact div_le_div_of_nonneg_right hm (sq_nonneg _)

end
end
end Sudoku.Network.Masking
