module

public import Sudoku.PhaseRatio
public import Sudoku.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for the comparison ratio using the unrotated phase costs -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Real Filter Scaling
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

def bill (z : Cell m → ℂ) := ∑ l ∈ badLines z, lineCost z l

theorem bill_nonneg (hu : ∀ e, ‖z e‖ = 1) : 0 ≤ bill z :=
  sum_nonneg fun l _ ↦ lineCost_nonneg hu l

theorem energy_bill (hu : ∀ e, ‖z e‖ = 1) :
    energySum (z - 1) ≤ 18 * m + bill z := by
  have he : ∑ l, lineCost z l = energySum (z - 1) := by
    rw [Fintype.sum_sum_type]
    simp only [lineCost, line, energySum, Pi.sub_apply, Pi.one_apply, phase_sq (hu _),
      ← mul_sum]
    rw [sum_comm (f := fun j i ↦ 1 - (z (i,j)).re), two_mul]
  rw [← he, bill, badLines, sum_filter, ← sub_le_iff_le_add, ← sum_sub_distrib]
  apply (sum_le_sum (g := fun _ ↦ (9 : ℝ)) fun l _ ↦ ?_).trans_eq
  · simp [Line]; ring
  split <;> linarith

private theorem cheap_lines (hm : 10^12 ≤ m) (hu : ∀ e, ‖z e‖ = 1)
    (hb : bill z ≤ m / 10^10) : LineBound (z - 1) (1 / 45056) := by
  have hr : (10^12 : ℝ) ≤ m := by exact_mod_cast hm
  have h (l : Line m) : lineCost z l ≤ m / 10^10 := by
    by_cases hl : 9 ≤ lineCost z l
    · exact (single_le_sum (f := lineCost z) (fun i _ ↦ lineCost_nonneg hu i)
        (mem_filter.mpr ⟨mem_univ _,hl⟩ : l ∈ badLines z)).trans hb
    linarith
  have ht (l : Line m) : ∑ j, ‖(z-1) (line l j)‖ ≤ (m : ℝ) * (1 / 45056) := by
    have he := line_cauchy (fun j ↦ ‖(z-1) (line l j)‖)
    simp only [Pi.sub_apply, Pi.one_apply, phase_sq (hu _), ← mul_sum] at he ⊢
    rw [← lineCost] at he
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [he, mul_le_mul_of_nonneg_left (h l) (Nat.cast_nonneg (α := ℝ) m),
      sq_nonneg (m : ℝ)]
  exact ⟨fun i ↦ ht (.inl i), fun j ↦ ht (.inr j)⟩

theorem small_representative : ∀ᶠ m : ℕ in atTop, ∀ z ∈ comparisonSet m,
    ‖comparisonRatio z‖ ≤ exp ((m : ℝ)^2 / 10^11) := by
  have ht : Tendsto growth atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 20⁻¹)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (10^24)), eventually_ge_atTop 1]
    with m hg hm z hz
  obtain ⟨a,b,ha,hb,hu,ho⟩ := hz
  let w := rescale z a b
  let F := univ.filter fun e ↦ radius m ≤ ‖w e - 1‖
  have hf : (F.card : ℝ) ≤ growth m ^ 19 := by
    have hk : F.card < cutoff m := lt_of_not_ge ho
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hk)).trans (Nat.floor_le (by positivity))
  have he : radius m + 3 * F.card / (m : ℝ) ≤ 1 / 10^22 := by
    have hp : 0 < growth m := by linarith
    have hr : radius m ≤ 1 / growth m :=
      one_div_le_one_div_of_le hp (le_self_pow₀ (by linarith) (by decide : 9 ≠ 0))
    have hn : 3 * F.card / (m : ℝ) ≤ 3 / growth m := by
      rw [← growth_pow m]
      field_simp
      linarith
    have hs := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10^24) hg
    rw [show 3 / growth m = 3 * (1 / growth m) by ring] at hn
    linarith
  have hd : 0 ≤ radius m := by unfold radius growth; positivity
  have hl : LineBound (w-1) (radius m + 3 * F.card / (m : ℝ)) :=
    lineBound_exceptions hm hd F
      (fun e h ↦ le_of_not_ge fun h' ↦ h (mem_filter.mpr ⟨mem_univ _,h'⟩))
      (fun e _ ↦ (hu e).le.trans (by norm_num))
  have hr (i) : ∑ j, ‖(w-1) (i,j)‖^2 ≤ 2 * (m : ℝ) * (1 / 10^22) := by
    apply (sum_le_sum (g := fun j ↦ 2 * ‖(w-1) (i,j)‖) fun j _ ↦ ?_).trans
    · rw [← mul_sum]
      linarith only [hl.rows i, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)]
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le (w (i,j)) 1).trans (by unfold w; rw [hu,norm_one]; norm_num)
  rw [← ratio_invariant m z a b ha hb]
  apply (phase_ratio hm (by positivity) (by linarith) hl hu).trans
  apply exp_le_exp.mpr
  have hs := sum_le_sum (s := univ) fun i _ ↦ hr i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  unfold energySum
  linarith only [hs,sq_nonneg (m : ℝ)]

theorem ratio_bill : ∀ᶠ m : ℕ in atTop, ∀ z ∈ comparisonSet m, (∀ e, ‖z e‖ = 1) →
    ‖comparisonRatio z‖ ≤ exp (400000000000 * m + m / 4 * bill z) := by
  filter_upwards [small_representative, eventually_ge_atTop (10^12)] with m ht hm z hz hu
  by_cases h : bill z ≤ m / 10^10
  · apply (phase_ratio (by omega) (by norm_num) le_rfl (cheap_lines hm hu h) hu).trans
    apply exp_le_exp.mpr
    have hr : (10^12 : ℝ) ≤ m := by exact_mod_cast hm
    linarith [energy_bill hu, bill_nonneg hu, mul_le_mul_of_nonneg_right hr (bill_nonneg hu)]
  apply (ht z hz).trans
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg (α := ℝ) m),
    sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]

end
end
end Sudoku.Mesh
