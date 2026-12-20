module

public import Sudoku.ParallelCount
public import Sudoku.DiscSeries

/-! # Summing the masks with many parallel edges -/

namespace Sudoku.Network.Disc
@[expose] public section
open Finset Filter Mesh Parallel
open Masking (lower level)
open scoped Classical
noncomputable section
variable {m A T : ℕ}

def repeated (T : ℕ) (p : Mask m) := markCount p ≤ 100 * (twins T p).card

def multiplier (T : ℕ) := ⌈rate ^ (100 * (4*T))⌉₊
def allowance (T : ℕ) := rate ^ (100 * (threshold T (multiplier T) + 4*T))

theorem allowance_nn (T : ℕ) : 0 ≤ allowance T :=
  pow_nonneg (zero_le_one.trans rate_ge) _

theorem repeated_allocation (ht : 0 < T) (m A : ℕ) :
    ∃ D : ℝ, rate ^ A ≤ allowance T * D ∧
      Masking.Allocation ((level m A).filter (repeated T)) A D := by
  let N := threshold T (multiplier T)
  let q := (A/100 - N) / (4*T)
  refine ⟨((multiplier T : ℕ) : ℝ)^q,?_,?_⟩
  · have hq : A ≤ 100 * (N + 4*T) + 100 * (4*T) * q := by
      have he : 4*T*q + (A/100 - N) % (4*T) = A/100 - N := Nat.div_add_mod _ _
      have hb := Nat.mod_lt (A/100 - N) (by omega : 0 < 4*T)
      rw [mul_assoc 100 (4*T) q]
      omega
    apply (pow_le_pow_right₀ rate_ge hq).trans
    rw [pow_add,pow_mul _ (100 * (4*T)) q]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (pow_nonneg (zero_le_one.trans rate_ge) _) (Nat.le_ceil _) _) (allowance_nn _)
  intro P t k hP hf hr hc
  have hu : count P t k * multiplier T ^ q ≤ A.factorial := by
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
  have he : (P.card:ℝ) * Masking.facts t * Masking.facts k * (multiplier T:ℝ)^q ≤ A.factorial := by
    unfold count at hu
    exact_mod_cast hu
  exact le_trans (le_of_eq (by ring)) he

theorem repeated_eventually (ht : 0 < T) : ∀ᶠ m : ℕ in atTop, ∀ A < lower m,
    ∑ p ∈ level m A with repeated T p, majorant p ≤ allowance T * (1/2:ℝ)^A := by
  have hg : Tendsto growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  filter_upwards [growth_large,eventually_ge_atTop 1,hg.eventually (eventually_ge_atTop (10^19 * 1))]
    with m h hm hL A ha
  obtain ⟨D,hd,hf⟩ := repeated_allocation ht m A
  have he := allocated_moment hm h.1 h.2 zero_le_one (T := 1) (by simp) zero_le_one hL ha
    (filter_subset ..) hf
  simp only [one_pow,one_mul] at he
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le rate_ge) A)
  apply (mul_le_mul_of_nonneg_right hd (sum_nonneg fun _ _ ↦ majorant_nn _)).trans
  rw [mul_assoc,mul_left_comm (rate^A),← mul_pow]
  exact mul_le_mul_of_nonneg_left (he.trans (pow_le_pow_left₀ massBase_nn
    (by unfold rate; linarith) A)) (allowance_nn _)

end
end
end Sudoku.Network.Disc
