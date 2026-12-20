module

public import Sudoku.BandEstimate

/-! # Bounded analytic insertions in the independent cell comparison -/

namespace Sudoku.Mesh
@[expose] public section
open AnalyticWeights Filter Finset Real Metric Topology
open scoped Classical
noncomputable section
variable {m q : ℕ} {C : ℝ} {v : (Cell m → ℂ) → ℂ} {ζ : ℂ}

def BoundedInsertion (C : ℝ) (v : (Cell m → ℂ) → ℂ) : Prop :=
  GaugeInvariant v ∧ ∀ F : Finset (Cell m), F.card < cutoff m →
    ∀ u : Cell m → ℂ, (∀ e, ‖u e‖ = 1) →
    regular 1 (radius m) (fun z ↦ v (freeze F u z)) ∧
    ∀ z, inside 1 (radius m) z → ‖v (freeze F u z)‖ ≤ C

theorem BoundedInsertion.on_region (h : BoundedInsertion C v) (hm : 0 < m)
    {z : Cell m → ℂ} (hz : z ∈ comparisonSet m) : ‖v z‖ ≤ C := by
  obtain ⟨a,b,ha,hb,hu,ho⟩ := hz
  let w := rescale z a b
  let F := univ.filter fun e ↦ radius m ≤ ‖w e - 1‖
  let y := fun e ↦ if e ∈ F then (1:ℂ) else w e
  have hr : 0 < radius m := by unfold radius growth; positivity
  have hy : inside 1 (radius m) y := by
    intro e
    by_cases he : e ∈ F
    · simpa [y,he] using (mem_ball_self (by positivity : 0 < 64*radius m) (x := (1:ℂ)))
    have ht : ‖w e - 1‖ < radius m := lt_of_not_ge fun t ↦ he (mem_filter.mpr ⟨mem_univ _,t⟩)
    rw [mem_ball,dist_eq_norm_sub,show y e = w e from ite_eq_right he]
    linarith
  have he : freeze F w y = w := by funext e; by_cases he : e ∈ F <;> simp [freeze,y,he]
  simpa only [he,w,h.1 z a b ha hb] using (h.2 F (lt_of_not_ge ho) w hu).2 y hy

def insertRatio (v : (Cell m → ℂ) → ℂ) (z : Cell m → ℂ) := v z * comparisonRatio z

theorem insertion_tail : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    ∀ (C : ℝ) (v : (Cell m → ℂ) → ℂ), 0 ≤ C → BoundedInsertion C v →
    ‖productAverage ζ (m^4) ((comparisonSet m).indicator (insertRatio v)) -
      productAverage ζ (m^4) ((rawRegion m).indicator (insertRatio v))‖ ≤
      C * exp (-(m:ℝ)/2) := by
  filter_upwards [ratio_bill,growth_large,eventually_ge_atTop 20000000000]
    with m hr hg hm ζ hz C v hC hv
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have ht : log m + 1 ≤ tilt m (radius m) := by
    rw [cutoff_tilt hm']
    nlinarith [hg.1,hg.2]
  have hq : 4*m < m^4 := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right hm' (by decide : 2 ≤ 4))
    nlinarith
  have hx := (absolute_difference hm hz hq ht hr).trans (exp_le_exp.mpr
    ((cutoff_gain hm' hg.1 hg.2).trans (show -(m:ℝ)*growth m/256 ≤ -(m:ℝ)/2 by
      linarith [mul_le_mul_of_nonneg_right hg.1 (Nat.cast_nonneg (α := ℝ) m)])))
  apply le_trans _ (mul_le_mul_of_nonneg_left hx hC)
  rw [productAverage,productAverage,← sub_div,← sum_sub_distrib,norm_div,norm_pow,
    Complex.norm_natCast,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro k _
  let z := phase ζ k
  by_cases hc : z ∈ comparisonSet m
  · have he : (comparisonSet m).indicator (insertRatio v) z -
        (rawRegion m).indicator (insertRatio v) z = v z * difference z := by
      by_cases ho : z ∈ rawRegion m <;> simp [difference,insertRatio,hc,ho]
    rw [← sub_mul,he,mul_assoc,norm_mul]
    exact mul_le_mul_of_nonneg_right (hv.on_region hm' hc) (norm_nonneg _)
  have ho : z ∉ rawRegion m := by
    intro ho
    apply hc
    refine ⟨1,1,fun _ ↦ one_ne_zero,fun _ ↦ one_ne_zero,?_⟩
    rw [show rescale z 1 1 = z by funext e; simp [rescale]]
    exact ⟨fun e ↦ by simp [z,phase,hz.norm'_eq_one (by positivity)],ho⟩
  rw [Set.indicator_of_notMem hc,Set.indicator_of_notMem ho,zero_mul,sub_zero,norm_zero]
  positivity

private theorem insertion_raw [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hq : m^2 < q) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hC : 0 ≤ C) (hv : BoundedInsertion C v)
    {G : Finset (Cell m) → (Cell m → ℂ) → ℂ}
    (s : Scheme (meshPoint (q := q) ζ) (nearLaw ζ m) 1 (radius m) (cellDefect m) G)
    (hs : ∀ z, inside 1 (radius m) z → comparisonRatio z = Complex.exp (G ∅ z)) :
    ‖productAverage ζ q ((rawRegion m).indicator (insertRatio v))‖ ≤
      C * (peakDefect m + 1) * ‖Complex.exp (G univ 1)‖ := by
  have hm' : 0 < m := by omega
  have h := near_law hz hm hq hg hl
  have hn : nearMass ζ q m ≠ 0 := by
    intro hn
    have ht := h.mass
    simp [nearLaw,hn] at ht
  let D := C * (1+cellDefect m)^(m^2) * ‖Complex.exp (G univ 1)‖
  have hd : 0 ≤ D := by have := s.nonneg; unfold D; positivity
  have ha : ∑ F : Finset (Cell m), allot F = (penalty m + (1+farCost m))^(m^2) := by
    simpa only [allot,prod_const,card_univ,show Fintype.card (Cell m) = m^2 by simp [Cell,sq]]
      using (Fintype.prod_add (fun _ : Cell m ↦ penalty m) (fun _ ↦ 1+farCost m)).symm
  rw [freeze_expansion h hn]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ F : Finset (Cell m), allot F * D)
  · apply sum_le_sum
    intro F _
    by_cases hf : F.card < cutoff m
    · rw [ite_eq_left hf,freezeSum]
      apply (norm_sum_le _ _).trans
      let A := exp (4718592 * F.card) * D
      apply le_trans (b := ∑ k : Cell m → Fin q, ‖∏ e, outerWeight ζ F e (k e)‖ * A)
      · apply sum_le_sum
        intro k _
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hu (e) : ‖phase ζ k e‖ = 1 := by simp [phase,hz.norm'_eq_one (NeZero.ne q)]
        obtain ⟨hr,hb⟩ := hv.2 F hf _ hu
        have ht := enlarged_cutoff hg hf
        have hx : regular 1 (radius m) (fun z ↦ insertRatio v (freeze F (phase ζ k) z)) :=
          fun z hz j ↦ (hr z hz j).mul (frozen_regular hm' h.pos ht hu z hz j)
        apply (s.majorize h hx (show 0 ≤ C * exp (4718592 * F.card) by positivity) _
          univ 1 (fun _ ↦ mem_ball_self (by linarith [h.pos]))).trans_eq
        · rw [card_univ,show Fintype.card (Cell m) = m^2 by simp [Cell,sq]]
          unfold A D; ring
        intro z hz'
        rw [insertRatio,norm_mul,mul_assoc,← hs z hz',mul_comm (exp _)]
        exact mul_le_mul (hb z hz') (frozen_bound hm' h.pos ht hu hz') (norm_nonneg _) hC
      rw [← sum_mul]
      apply (mul_le_mul_of_nonneg_right (outer_bound hz hm hq hg hl F)
        (show 0 ≤ A by unfold A; positivity)).trans_eq
      rw [allot,penalty,mul_pow,← exp_nat_mul,mul_comm (F.card : ℝ)]
      unfold A; ring
    rw [ite_eq_right hf,norm_zero]
    unfold allot penalty farCost
    positivity
  rw [← sum_mul,ha,peakDefect,sub_add_cancel]
  exact le_of_eq (by unfold D; ring)

private theorem log_budget : ∀ᶠ m : ℕ in atTop,
    (peakDefect m + 1) * ‖Complex.exp (logPeak m)‖ ≤ 2 * exp 2 * exp (-(m:ℝ)/2) := by
  have hc : CumulantEstimate := by
    rw [cumulants_iff_sixth,sixth_iff_full,full_iff_sparse,sparse_iff_last_three,
      last_three_iff_word,word_iff_pattern,pattern_iff_short]
    exact short_estimate
  have hh := tendsto_zero_iff_norm_tendsto_zero.mp hc
  filter_upwards [defect_small.eventually (gt_mem_nhds zero_lt_one),
    hh.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with m hd hl hm
  have ht : (1:ℝ) ≤ m := by exact_mod_cast hm
  change (m:ℝ) * peakDefect m < 1 at hd
  change ‖(m:ℂ) * (logPeak m - Sudoku.exponent m)‖ < 1 at hl
  rw [norm_mul,Complex.norm_natCast] at hl
  have hr := Complex.re_le_norm (logPeak m - Sudoku.exponent m)
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  have hx : (logPeak m).re ≤ 2 + -(m:ℝ)/2 := by
    unfold Sudoku.exponent at *
    nlinarith [show 0 ≤ 1 / (12*(m:ℝ)) by positivity]
  rw [Complex.norm_exp,mul_assoc,← exp_add]
  exact mul_le_mul (by nlinarith) (exp_le_exp.mpr hx) (exp_pos _).le (by norm_num)

private theorem canonical_bound : ∀ᶠ m : ℕ in atTop, ∀ (C : ℝ) (v : (Cell m → ℂ) → ℂ),
    0 ≤ C → BoundedInsertion C v →
    ‖productAverage (Complex.exp (2 * Real.pi * Complex.I / ((m^4:ℕ):ℂ))) (m^4)
      ((comparisonSet m).indicator (insertRatio v))‖ ≤ C * (1 + 2 * exp 2) * exp (-(m:ℝ)/2) := by
  filter_upwards [insertion_tail,log_budget,growth_large,eventually_ge_atTop 1000]
    with m ht hb hg hm C v hC hv
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((m^4:ℕ):ℂ))
  have hz : IsPrimitiveRoot ζ (m^4) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hq : m^2 < m^4 := Nat.pow_lt_pow_right (by omega) (by decide)
  have h := near_law hz hm hq hg.1 hg.2
  have hp : 0 < growth m := by linarith [hg.1]
  have hr : 0 < radius m := h.pos
  have hs : radius m ≤ 1/10^8 :=
    one_div_le_one_div_of_le (by norm_num) ((show (10:ℝ)^8 ≤ growth m by linarith [hg.1]).trans
      (le_self_pow₀ (by linarith [hg.1]) (by decide : 9 ≠ 0)))
  have hs' : radius m ≤ 1/10^7 := by linarith
  have hd : 64*(10^11*radius m^2) ≤ 1/100 := by
    linarith [pow_le_pow_left₀ hr.le hs 2]
  have hf := logRatio_regular hm' hr hs'
  have s := h.cubic_scheme hf hd (h.increments hf (by positivity) (logRatio_oscillation hm' hr hs'))
  have hi := insertion_raw hz hm hq hg.1 hg.2 hC hv s (by
    intro z hz'
    rw [h.envelope_empty,exp_logRatio hm' (in_logDisc.mpr (fun e ↦
      ball_subset_ball (show 64*radius m ≤ 64*(1/10^7) by linarith) (hz' e)))])
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add (ht ζ hz C v hC hv) hi).trans
  rw [mul_assoc C (peakDefect m + 1)]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hC)).trans_eq (by ring)

theorem product_root [NeZero q] {ξ : ℂ} (hz : IsPrimitiveRoot ζ q) (hx : IsPrimitiveRoot ξ q)
    (v : (Cell m → ℂ) → ℂ) : productAverage ζ q v = productAverage ξ q v := by
  have hs (j : Fin q) : ∃ i : Fin q, ξ ^ i.val = ζ ^ j.val := by
    obtain ⟨i,hi,he⟩ := hx.eq_pow_of_pow_eq_one (show (ζ ^ j.val) ^ q = 1 by
      rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow])
    exact ⟨⟨i,hi⟩,he⟩
  choose f hf using hs
  let g := fun k : Cell m → Fin q ↦ f ∘ k
  have hg : Function.Injective g := by
    intro a b he
    funext e
    apply Fin.ext
    apply hz.pow_inj (a e).isLt (b e).isLt
    rw [← hf,← hf,show f (a e) = f (b e) from congrFun he e]
  unfold productAverage
  congr 1
  apply Fintype.sum_bijective g ⟨hg,Finite.surjective_of_injective hg⟩
  intro k
  rw [show phase ξ (g k) = phase ζ k by funext e; exact hf (k e)]

theorem insertion_bound : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    ∀ (C : ℝ) (v : (Cell m → ℂ) → ℂ), 0 ≤ C → BoundedInsertion C v →
    ‖productAverage ζ (m^4) ((comparisonSet m).indicator (insertRatio v))‖ ≤
      C * (1 + 2 * exp 2) * exp (-(m:ℝ)/2) := by
  filter_upwards [canonical_bound,eventually_ge_atTop 1] with m h hm ζ hz C v hC hv
  let _ : NeZero m := ⟨by omega⟩
  rw [product_root hz (Complex.isPrimitiveRoot_exp _ (by positivity))]
  exact h C v hC hv

end
end
end Sudoku.Mesh
