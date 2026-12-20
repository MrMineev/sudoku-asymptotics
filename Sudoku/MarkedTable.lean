module

public import Sudoku.LowTail
public import Sudoku.FewRows
public import Sudoku.ProductTable

/-! # Transfer the vector of low-degree coefficients before taking norms -/

namespace Sudoku.Network.Masking
@[expose] public section
open Filter Finset Real Mesh Topology
open scoped Classical
noncomputable section
variable {m : ℕ} {ζ : ℂ}

def observable (z : Cell m → ℂ) : Output m := fun p x ↦
  ∑ y, (∏ s, (markedMatrix z (marginal z) (active p s) (requests y s)).permanent /
    (permMatrix z).permanent) * response p x y

theorem observable_invariant (p : Mask m) (x : Labels m) :
    GaugeInvariant (fun z ↦ observable z p x) := by
  intro z a b ha hb
  have h₁ := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) ↦ ha i)
  have h₂ := prod_ne_zero_iff.mpr (fun j (_ : j ∈ univ) ↦ hb j)
  have hc : marginal (rescale z a b) = marginal z := by
    funext i j
    simp only [marginal,spike,marked_rescale,permanent_rescale,mul_div_mul_right _ _ h₂,
      mul_div_mul_right _ _ h₁]
  simp only [observable,hc,marked_rescale,permanent_rescale,mul_div_mul_right _ _ h₂,
    mul_div_mul_right _ _ h₁]

theorem observable_eq {z : Cell m → ℂ} (hz : (permMatrix z).permanent ≠ 0)
    (p : Mask m) (x : Labels m) :
    atFrequency z (marginal z) p x =
      (m.factorial:ℂ)^(m^2) * (observable z p x * integrand z) := by
  have hf : (m.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [frequency_factor,integrand,observable,div_pow,← mul_div_assoc,← mul_div_assoc,
    mul_left_comm,mul_div_cancel₀ _ (pow_ne_zero _ hf),sum_mul]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,mul_right_comm,
    div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  rfl

def inserted (p : Mask m) (x : Labels m) :=
  (comparisonSet m).indicator fun z ↦ observable z p x * comparisonRatio z

theorem inserted_invariant (p : Mask m) (x : Labels m) : GaugeInvariant (inserted p x) := by
  intro z a b ha hb
  have hr : rescale z a b ∈ comparisonSet m ↔ z ∈ comparisonSet m := by
    unfold comparisonSet Mesh.sparse
    exact saturation_invariant _ z a b ha hb
  simp only [inserted,Set.indicator,hr,observable_invariant p x z a b ha hb,
    ratio_invariant m z a b ha hb]

def markedAverage (m : ℕ) (ζ : ℂ) : Output m :=
  fun p x ↦ productAverage ζ (m^4) (inserted p x)

theorem central_piece (hm : 1 < m) (hg : 10^16 ≤ growth m)
    (hz : IsPrimitiveRoot ζ (m^4)) (c : Frequencies m (m^4) → Centres m)
    (hc : ∀ k ∈ central m ζ, c k = marginal (phase ζ k)) :
    piece ζ c (central m ζ) =
      ((skeletonCount m : ℂ)⁻¹ * (skeletonMain m : ℂ)) • markedAverage m ζ := by
  have hq : m^3 < m^4 := Nat.pow_lt_pow_right hm (by decide)
  have h₀ : 0 < m := by omega
  have hr : 0 ≤ radius m := by unfold radius growth; positivity
  have hs := (cutoff_small hg).trans (by norm_num : (1:ℝ)/45056 ≤ 1/4096)
  funext p x
  have hi := inserted_invariant p x
  have he : (∑ k ∈ central m ζ, atFrequency (phase ζ k) (c k) p x) =
      (m.factorial:ℂ)^(m^2) * ∑ k : Frequencies m (m^4),
        inserted p x (phase ζ k) * (blockAverage (phase ζ k) / ∏ e, phase ζ k e ^ m) := by
    rw [central,sum_filter,mul_sum]
    apply sum_congr rfl
    intro k _
    by_cases ht : phase ζ k ∈ comparisonSet m
    · rw [ite_eq_left ht]
      obtain ⟨h₁,h₂⟩ := sparse_nonzero h₀ hr hs ht
      rw [hc k (mem_filter.mpr ⟨mem_univ _,ht⟩),observable_eq h₁,inserted,
        Set.indicator_of_mem ht,mul_assoc,comparisonRatio,← mul_div_assoc,div_mul_cancel₀ _ h₂]
      rfl
    · simp [inserted,ht]
  have hf : ((m^3).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [piece,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,he,markedAverage,
    product_table h₀ hz hq hi,tableAverage]
  rw [show (∑ k : Frequencies m (m^4), inserted p x (phase ζ k) *
      (blockAverage (phase ζ k) / ∏ e, phase ζ k e ^ m)) = _ from
    (eq_div_iff hf).mpr ((mul_comm _ _).trans (table_comparison hz hq hi).symm)]
  ring

theorem small_table : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    √(smallTotal m) ≤
      (skeletonCount m : ℝ)⁻¹ * skeletonMain m *
        joint (interval m 0 (lower m)) (markedAverage m ζ) + exp (-(m:ℝ)) := by
  filter_upwards [low_tail,growth_large,eventually_ge_atTop 2] with m ht hg hm ζ hz
  let c : Frequencies m (m^4) → Centres m :=
    fun k ↦ if k ∈ central m ζ then marginal (phase ζ k) else 0
  have he : piece ζ c (central m ζ)ᶜ = piece ζ 0 (central m ζ)ᶜ := by
    unfold piece
    refine congrArg ((skeletonCount m : ℂ)⁻¹ • ·) ?_
    refine congrArg ((((m^4 : ℕ) : ℂ) ^ (m^2))⁻¹ • ·) ?_
    apply sum_congr rfl
    intro k hk
    rw [show c k = 0 from ite_eq_right (mem_compl.mp hk)]
    rfl
  have hi : univ.filter (fun p : Mask m ↦ markCount p < lower m) = interval m 0 (lower m) := by
    ext; simp [interval]
  rw [smallTotal,hi]
  apply (marked_interval _ _ ζ hz (Nat.pow_lt_pow_right hm (by decide)) c (central m ζ)).trans
  rw [he,central_piece hm hg.1 hz c (fun k hk ↦ by simp [c,hk]),joint_smul,
    norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ skeletonMain m by unfold skeletonMain; positivity)]
  exact add_le_add le_rfl (ht ζ hz)

def TableBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    joint (interval m 0 (lower m)) (markedAverage m ζ) ≤ C * exp (-(m:ℝ)/2)

theorem bounded_small (h : TableBound) :
    ∃ B : ℝ, ∀ᶠ m : ℕ in atTop, smallTotal m ≤ B := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨r,hr,he⟩ := band_estimate
  refine ⟨(C+1)^2,?_⟩
  filter_upwards [small_table,h,he,eventually_ge_atTop 2,
    hr.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with m ht hc hs hm h₁
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : -(m:ℝ)/2 ≤ Sudoku.exponent m + r m := by
    change -1 < (m : ℝ) * r m at h₁
    have hu : 1/(12 * (m:ℝ)) ≤ 1/12 := by gcongr; linarith
    unfold Sudoku.exponent
    nlinarith
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((m^4:ℕ):ℂ))
  have hz : IsPrimitiveRoot ζ (m^4) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hp : 0 < skeletonMain m := by unfold skeletonMain; positivity
  rw [← sqrt_le_left (show 0 ≤ C+1 by positivity)]
  apply (ht ζ hz).trans
  apply add_le_add _ (exp_le_one_iff.mpr (by simp))
  rw [hs, mul_assoc,inv_mul_le_iff₀ (mul_pos hp (exp_pos _)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [mul_comm]
  exact (hc ζ hz).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₂) hC)

theorem small_of_table (h : TableBound) :
    Tendsto (fun m : ℕ ↦ smallTotal m / (m:ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := bounded_small h
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun m : ℕ ↦ B / (m:ℝ)^2) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop))
  · exact Eventually.of_forall fun m ↦
      div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  exact hB.mono fun m hm ↦ div_le_div_of_nonneg_right hm (sq_nonneg _)

theorem statement_of_table (h : TableBound) : SudokuTarget.Statement :=
  Compression.statement_of_smallTotal (small_of_table h)

end
end
end Sudoku.Network.Masking
