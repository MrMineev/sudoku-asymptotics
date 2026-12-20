module

public import Sudoku.RectangleLowStack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # It remains to control large total degrees and the nonempty high-row sectors -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Network.Masking Filter
open scoped Classical
noncomputable section
variable {m k h : ℕ} {c δ : ℝ}

def largeMarks (m k : ℕ) := (lightMasks m k).filter fun p ↦ smallLimit m < total p

def degreeTail (k : ℕ) (f : Placement m h) :=
  ∑ p ∈ largeMarks m k, rms (read f p)^2

theorem closed_large : ClosedDegrees (largeMarks m k) := by
  intro p hp r hr
  obtain ⟨hp,ha⟩ := mem_filter.mp hp
  have he : total r = total p :=
    sum_congr rfl fun i _ ↦ congrArg Fin.val (congrFun hr i)
  exact mem_filter.mpr ⟨closed_light _ hp _ hr,he.symm ▸ ha⟩

theorem light_split (k : ℕ) (f : Placement m h) :
    lightSum k f = (∑ p ∈ smallMarks (lightMasks m k), rms (read f p)^2) + degreeTail k f := by
  have he : largeMarks m k = (lightMasks m k).filter (fun p ↦ ¬ total p ≤ smallLimit m) := by
    ext; simp [largeMarks]
  rw [degreeTail,he]
  exact (sum_filter_add_sum_filter_not (lightMasks m k) (fun p ↦ total p ≤ smallLimit m)
    (fun p ↦ rms (read f p)^2)).symm

theorem leaf_subset (i : Fin k) : leafMasks m i ⊆ lightMasks m k := by
  intro p hp
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
  obtain ⟨hn,hl⟩ := mem_filter.mp hS
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun he ↦ (mem_erase.mp hn).1 ?_,mem_univ _⟩,?_⟩
  · simpa [singleMask,emptyMask] using congrFun he i
  intro j
  by_cases hj : j = i
  · simpa [hj,singleMask] using hl
  simp [singleMask,hj,emptyMask,Light]

theorem leaf_split (f : Placement m h) (i : Fin k) :
    leafSum f i ≤ (∑ p ∈ smallMarks (leafMasks m i), rms (read f p)^2) + degreeTail k f := by
  have he : leafSum f i = ∑ p ∈ leafMasks m i, rms (read f p)^2 := by
    rw [leafMasks,sum_image]
    · rfl
    intro S _ T _ h
    simpa [singleMask] using congrFun h i
  rw [he,← sum_filter_add_sum_filter_not (leafMasks m i) (fun p ↦ total p ≤ smallLimit m)]
  apply add_le_add le_rfl
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ sq_nonneg _)
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨leaf_subset i hp,lt_of_not_ge h⟩

def FewBound (c δ : ℝ) (k : ℕ) (f : Placement m h) :=
  ∀ b : Fin k → Bool, 0 < (pinned b).card → ((pinned b).card:ℝ) < δ * m →
    discount c m ^ (pinned b).card * exposedCost f b ≤ exp (-2 * m)

def ManyBound (δ : ℝ) (k : ℕ) (f : Placement m h) :=
  ∀ b : Fin k → Bool, δ * m ≤ ((pinned b).card:ℝ) → block f b ≤ exp (-2 * m)

theorem high_bound (hc : Hybrid c m) (hk : k ≤ m) {f : Placement m h}
    (hf : FewBound c δ k f) (hm : ManyBound δ k f) :
    highSum k f ≤ exp (-(m:ℝ)) := by
  let S := (univ : Finset (Fin k → Bool)).erase (fun _ ↦ false)
  have he (b : Fin k → Bool) (hb : b ∈ S) : block f b ≤ exp (-2*m) := by
    rcases le_or_gt (δ * m) ((pinned b).card:ℝ) with h|h
    · exact hm b h
    apply (exposed_bound hc f b).trans (hf b _ h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (mem_erase.mp hb).1
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa using hi⟩⟩
  have hs : (S.card:ℝ) ≤ (2:ℝ)^m := by
    have hh : S.card ≤ 2^k := by simpa using card_le_univ S
    exact_mod_cast hh.trans (Nat.pow_le_pow_right (by decide) hk)
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,show -(m:ℝ) = (m:ℝ) + -2*m by ring,exp_add]
  apply mul_le_mul_of_nonneg_right (hs.trans _) (exp_pos _).le
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) m

theorem leaf_high {f : Placement m h} (hd : 1 < δ * m) (hf : FewBound c δ k f) (i : Fin k) :
    discount c m * exposedCost f (singleHigh i) ≤ exp (-(m:ℝ)) := by
  have he : pinned (singleHigh i) = {i} := by
    ext j
    rw [pinned,mem_filter]
    by_cases hj : j = i <;> simp [singleHigh,hj]
  have ht := hf (singleHigh i)
  rw [he,card_singleton,Nat.cast_one,pow_one] at ht
  exact (ht (by decide) hd).trans (exp_le_exp.mpr (by linarith))

def remainderConstant := √(lowConstant + 8)

theorem spectrum_of_remainders (hc : Hybrid c m) (hh : h < m) (hp : 0 < k) (hk : k+1 < m)
    (hd : 1 < δ * m) (f : Placement m h)
    (hl : ∀ i : Fin k, ∑ p ∈ smallMarks (leafMasks m i), rms (read f p)^2 ≤ (leafConstant / m)^2)
    (hs : ∑ p ∈ smallMarks (lightMasks m k), rms (read f p)^2 ≤ ((k:ℝ)/m)^2 * lowConstant)
    (ht : degreeTail k f ≤ exp (-(m:ℝ))) (hf : FewBound c δ k f) (hm : ManyBound δ k f) :
    SpectrumBound k f remainderConstant := by
  have h0 : 0 < m := by omega
  have he : exp (-(m:ℝ)) ≤ 4 / (m:ℝ)^2 := by
    rw [show -(m:ℝ) = -(m/2:ℝ) + -(m/2:ℝ) by ring,exp_add,exp_neg,← sq]
    have hu : (exp (m/2:ℝ))⁻¹ ≤ 2 / (m:ℝ) := by
      rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [add_one_le_exp (m/2:ℝ)]
    simpa only [div_pow,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (by positivity) hu 2
  have hD : remainderConstant^2 = lowConstant + 8 :=
    sq_sqrt (by unfold lowConstant; positivity)
  apply spectrum_bound hc ⟨hh,by omega,Or.inr (by omega)⟩
  · intro i
    apply (add_le_add ((leaf_split f i).trans (add_le_add (hl i) ht))
      (leaf_high hd hf i)).trans
    rw [div_pow,div_pow,hD]
    have hu : leafConstant^2 / (m:ℝ)^2 ≤ lowConstant / (m:ℝ)^2 :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
    rw [add_div,show 8 / (m:ℝ)^2 = 2 * (4 / (m:ℝ)^2) by ring]
    linarith
  rw [light_split,mul_pow,hD]
  apply (add_le_add (add_le_add hs ht) (high_bound hc (by omega) hf hm)).trans
  have hu : (1:ℝ) ≤ k := by exact_mod_cast hp
  have hv : 4 / (m:ℝ)^2 ≤ 4 * ((k:ℝ)/m)^2 := by
    rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith

def DegreeEstimate : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ f : Placement m h, degreeTail k f ≤ exp (-(m:ℝ))

def FewEstimate : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ f : Placement m h, FewBound c δ k f

def ManyEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ f : Placement m h, ManyBound δ k f

theorem spectrum_of_tails (ha : DegreeEstimate) (hb : FewEstimate) (he : ManyEstimate) :
    InteriorSpectrum := by
  obtain ⟨c,hc,hv⟩ := hybrid_frame
  obtain ⟨δ,hd,hf⟩ := hb c hc
  have hu : Tendsto (fun m : ℕ ↦ δ * (m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  refine ⟨remainderConstant,sqrt_nonneg _,?_⟩
  filter_upwards [hv,hu.eventually (eventually_gt_atTop 1),leaf_low,low_stack,ha,hf,he δ hd]
    with m hv hu hl hs ht hf hm k h hp hk hh
  exact spectrum_of_remainders hv hh hp hk hu _ (hl k h hh hp hk _) (hs k h hh hp hk _)
    (ht k h hh hp hk _) (hf k h hh hp hk _) (hm k h hh hp hk _)

theorem statement_of_tails (ha : DegreeEstimate) (hb : FewEstimate) (he : ManyEstimate) :
    Statement := statement_of_spectrum (spectrum_of_tails ha hb he)

end
end
end Sudoku.Rect.Stack
