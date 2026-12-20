module

public import Sudoku.RectangleMaskSeries
public import Sudoku.IsolatedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Geometric bounds for exceptional masks and repeated pairs -/

namespace Sudoku.Rect.Stack.Masks
@[expose] public section
open Finset Network Real Filter Parallel
open Mesh (growth growth_large)
open Network.Disc (heavy repeated)
open Network.Masking (level)
open scoped Classical
noncomputable section
variable {m A T : ℕ} {K L D : ℝ}

def decay := 1 + 2 * momentBase
def rowCut := ⌈(decay ^ 100)^4⌉₊
def nonpairRate := (decay ^ 100)^rowCut
def unusual (p : Mask m) :=
  markCount p ≤ 100 * (heavy rowCut p + rowCut * nonpairs p)

theorem decay_ge : 1 ≤ decay := le_add_of_nonneg_right (by have := momentBase_nn; positivity)
theorem decay_pos : 0 < decay := zero_lt_one.trans_le decay_ge
theorem rowCut_pos : 0 < rowCut := Nat.ceil_pos.mpr (by have := decay_pos; positivity)

theorem geometric_sum {a : ℝ} (hd : 0 ≤ D)
    (ha : decay ^ A * a ≤ D * momentBase ^ A) : a ≤ D * (1/2:ℝ)^A := by
  have := decay_pos
  apply le_of_mul_le_mul_left _ (pow_pos this A)
  rw [mul_left_comm,← mul_pow]
  exact ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ momentBase_nn
    (by unfold decay; linarith) _) hd)

theorem eventual_moment (hk : 0 ≤ K) (ht : K^4 ≤ T) (hl : 0 ≤ L) :
    ∀ᶠ m : ℕ in atTop, ∀ A ≤ smallLimit m, ∀ (S : Finset (Mask m)) (D : ℝ),
      S ⊆ level m A → Masking.Allocation S A D →
      D * (∑ p ∈ S, K ^ heavy T p * L ^ nonpairs p * allMajorant p) ≤
        exp (L^2) * momentBase ^ A := by
  have h : Tendsto growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  filter_upwards [growth_large,eventually_ge_atTop 1,h.eventually (eventually_ge_atTop (10^19 * L))]
    with m hg hm hL A ha S D hS hd
  exact mask_moment hm (by linarith [hg.1]) hk ht hl hL ha hS hd

theorem unusual_sum : ∀ᶠ m : ℕ in atTop, ∀ A ≤ smallLimit m,
    ∑ p ∈ level m A with unusual p, allMajorant p ≤ exp (nonpairRate^2) * (1/2:ℝ)^A := by
  have hr := decay_pos
  let k := decay^100
  have hk : 0 ≤ k := pow_nonneg hr.le _
  filter_upwards [eventual_moment hk (show k^4 ≤ rowCut from Nat.le_ceil _)
    (pow_nonneg hk rowCut)] with m h A ha
  apply geometric_sum (by positivity)
  have hu := h A ha _ _ (Subset.refl _) (Masking.level_allocation m A)
  rw [one_mul] at hu
  apply le_trans _ hu
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset unusual _)
    (fun p _ _ ↦ mul_nonneg (by positivity) (allMajorant_nn p)))
  apply sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_right _ (allMajorant_nn p)
  have he := (mem_filter.mp hp).2
  unfold unusual at he
  rw [(mem_filter.mp (mem_filter.mp hp).1).2] at he
  simpa only [k,pow_mul,pow_add] using pow_le_pow_right₀ decay_ge he

def twinFactor (T : ℕ) := ⌈decay ^ (100 * (4*T))⌉₊
def twinCost (T : ℕ) := decay ^ (100 * (Parallel.threshold T (twinFactor T) + 4*T))

theorem twinCost_nn (T : ℕ) : 0 ≤ twinCost T := pow_nonneg decay_pos.le _

theorem twin_allocation (ht : 0 < T) (m A : ℕ) :
    ∃ D : ℝ, decay ^ A ≤ twinCost T * D ∧
      Masking.Allocation ((level m A).filter (repeated T)) A D := by
  let N := Parallel.threshold T (twinFactor T)
  let q := (A/100 - N) / (4*T)
  refine ⟨(twinFactor T : ℝ)^q,?_,?_⟩
  · have hq : A ≤ 100 * (N + 4*T) + 100 * (4*T) * q := by
      have he : 4*T*q + (A/100 - N) % (4*T) = A/100 - N := Nat.div_add_mod _ _
      have hb := Nat.mod_lt (A/100 - N) (by omega : 0 < 4*T)
      rw [mul_assoc 100 (4*T) q]
      omega
    apply (pow_le_pow_right₀ decay_ge hq).trans
    rw [pow_add,pow_mul _ (100 * (4*T)) q]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (pow_nonneg decay_pos.le _) (Nat.le_ceil _) _) (twinCost_nn _)
  intro P t k hP hf hr hc
  have hu : Parallel.count P t k * twinFactor T ^ q ≤ A.factorial := by
    by_cases ha : N ≤ A/100
    · apply tail (T := T) q hf hr hc
      intro p hp
      obtain ⟨he,hd⟩ := mem_filter.mp (hP hp)
      unfold repeated at hd
      rw [(mem_filter.mp he).2] at hd
      have hh : 4*T*q ≤ A/100 - N := Nat.mul_div_le _ _
      change N + 4*T*q ≤ _
      omega
    rw [show q = 0 by simp [q,Nat.sub_eq_zero_of_le (le_of_not_ge ha)],pow_zero,mul_one]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card hf)))
      (Masking.family_bound hr hc)
  have he : (P.card:ℝ) * Masking.facts t * Masking.facts k * (twinFactor T:ℝ)^q ≤ A.factorial := by
    unfold Parallel.count at hu
    exact_mod_cast hu
  exact le_trans (le_of_eq (by ring)) he

theorem plain_moment : ∀ᶠ m : ℕ in atTop, ∀ A ≤ smallLimit m,
    ∀ (S : Finset (Mask m)) (D : ℝ), S ⊆ level m A → Masking.Allocation S A D →
      D * (∑ p ∈ S, allMajorant p) ≤ exp 1 * momentBase ^ A := by
  simpa using eventual_moment (T := 1) zero_le_one (by simp) zero_le_one

theorem twin_sum : ∀ᶠ m : ℕ in atTop, ∀ A ≤ smallLimit m,
    ∑ p ∈ level m A with repeated rowCut p, allMajorant p ≤
      (twinCost rowCut * exp 1) * (1/2:ℝ)^A := by
  filter_upwards [plain_moment] with m h A ha
  obtain ⟨D,hd,hf⟩ := twin_allocation rowCut_pos m A
  have he := h A ha _ D (filter_subset ..) hf
  have hn := twinCost_nn rowCut
  apply geometric_sum (by positivity)
  apply (mul_le_mul_of_nonneg_right hd (sum_nonneg fun _ _ ↦ allMajorant_nn _)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left he hn

end
end
end Sudoku.Rect.Stack.Masks
