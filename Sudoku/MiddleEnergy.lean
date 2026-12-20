module

public import Sudoku.PivotMesh

/-! # An interval of exponentially small marked energy without phase restrictions -/

namespace Sudoku.Network.Masking
@[expose] public section
open Real Finset Mesh Filter
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem small_piece : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    ∀ L U : ℕ, (26 + 2 * log m) * U ≤ (m : ℝ)^2 →
      joint (interval m L U) (piece ζ 0 (large m ζ 40)ᶜ) ≤ exp (-(m : ℝ)^2) := by
  filter_upwards [count_loss,eventually_ge_atTop 100000] with m hc hm ζ hz L U hu
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hp : (0 : ℝ) < skeletonCount m := Nat.cast_pos.mpr (skeleton_pos _)
  let F := exp (1 + (26 + 2 * log m) * U)
  have hf : 0 ≤ F := (exp_pos _).le
  have hb : 0 ≤ prefactor m := by unfold prefactor; positivity
  apply (piece_le _ _ _ _).trans
  rw [div_le_iff₀ hp]
  apply le_trans (b := (∑ k : Frequencies m (m^4), prefactor m * damping (phase ζ k) * F) /
    ((m^4 : ℕ) : ℝ)^(m^2))
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (large m ζ 40)ᶜ)
      (fun _ _ _ ↦ by unfold damping; positivity))
    apply sum_le_sum
    intro k hk
    have hs : modulus (phase ζ k) ≤ exp (-40) :=
      le_of_not_ge fun h ↦ mem_compl.mp hk (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact small_joint hm' (fun e ↦ by simp [phase,hz.norm'_eq_one (by positivity)]) hs L U
  rw [← sum_mul,← mul_sum,mul_div_right_comm,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (damping_average hm hz) hb) hf).trans
  let G := exp (-20 * (m : ℝ)^2) * exp (14 * (m : ℝ)^2) * F
  apply le_trans (b := ((m.factorial : ℝ) * Mesh.mass m)^(m^2) * G)
  · unfold prefactor G
    rw [mul_pow]
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right ((mass_skeleton (by omega : 3 ≤ m)).trans hc)
    (by unfold G; positivity)).trans
  rw [mul_assoc,mul_comm (exp (-(m : ℝ)^2))]
  apply mul_le_mul_of_nonneg_left _ hp.le
  unfold G F
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm'
  nlinarith

theorem middle_energy : ∀ᶠ m : ℕ in atTop, ∀ L U : ℕ,
    100 * log m * m ≤ (L : ℝ) → (26 + 2 * log m) * U ≤ (m : ℝ)^2 →
    ∑ p ∈ interval m L U, markedEnergy p ≤ exp (-(m : ℝ)) := by
  filter_upwards [window_reduction,small_piece,eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 1 (threshold 40))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (threshold 40))]
    with m h₁ h₂ hm hlog hT L U hl hu
  obtain ⟨hlog,hR⟩ := max_le_iff.mp (show max 1 (threshold 40) ≤ log m from hlog)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) m)
  have hL : 10 ≤ L := by exact_mod_cast (show (10 : ℝ) ≤ L by linarith)
  have ht : threshold 40 * m ≤ L := by
    linarith [mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) m)]
  have hv : (U : ℝ) ≤ (m : ℝ)^2 := by
    linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) U),
      Nat.cast_nonneg (α := ℝ) U]
  have hw : threshold 40 * U ≤ (m : ℝ)^3 := by
    rw [show (m : ℝ)^3 = m * (m : ℝ)^2 by ring]
    exact mul_le_mul hT hv (by positivity) (by positivity)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((m^4 : ℕ) : ℂ))
  have hz : IsPrimitiveRoot ζ (m^4) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hs := (h₁ ζ hz 40 L U (by norm_num) hL hl ht hw 0).trans
    (add_le_add le_rfl (h₂ ζ hz L U hu))
  have hb : √(∑ p ∈ interval m L U, markedEnergy p) ≤ exp (-(m : ℝ)/2) := by
    apply hs.trans
    apply (add_le_add (exp_le_exp.mpr (show -(L : ℝ)/10 ≤ -(m : ℝ) by linarith))
      (exp_le_exp.mpr (show -(m : ℝ)^2 ≤ -(m : ℝ) by nlinarith))).trans
    rw [← two_mul,show -(m : ℝ)/2 = m/2 + -(m : ℝ) by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((m : ℝ)/2)]) (exp_pos _).le
  rw [sqrt_le_left (exp_pos _).le,← exp_nat_mul] at hb
  norm_num at hb
  exact hb.trans_eq (by congr 1; ring)

def lower (m : ℕ) := ⌈100 * log m * m⌉₊
def upper (m : ℕ) := ⌊(m : ℝ)^2 / (26 + 2 * log m)⌋₊

def outside (m : ℕ) := ∑ p ∈ (interval m (lower m) (upper m))ᶜ, markedEnergy p

theorem W_outside : ∀ᶠ m : ℕ in atTop, W m ≤ outside m := by
  filter_upwards [middle_energy,eventually_ge_atTop 1] with m he hm
  have hl := log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ m)
  have hu : (26 + 2 * log m) * upper m ≤ (m : ℝ)^2 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have h := he (lower m) (upper m) (Nat.le_ceil _) hu
  have hs := W_marked m
  rw [← sum_add_sum_compl (interval m (lower m) (upper m))] at hs
  unfold outside
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m))]

theorem statement_of_outside
    (h : Tendsto (fun m : ℕ ↦ outside m / (m : ℝ)^2) atTop (nhds 0)) :
    SudokuTarget.Statement := by
  apply statement_of_subquadratic_W
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with m hm
    let _ : NeZero m := ⟨by omega⟩
    exact div_nonneg (W_nonneg m) (sq_nonneg _)
  filter_upwards [W_outside] with m hm
  exact div_le_div_of_nonneg_right hm (sq_nonneg _)

end
end
end Sudoku.Network.Masking
