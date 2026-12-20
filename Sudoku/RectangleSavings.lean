module

public import Sudoku.RectangleBlocks
import Mathlib.Tactic.Ring

/-! # A summable majorant for the padded Gram energy -/

namespace Sudoku.Rect.Stack.Masks
@[expose] public section
open Finset Real Network Network.Letters Filter
open Network.Disc (leg repeated candidates Independent loss)
open Masking (level)
open scoped Classical
noncomputable section
variable {m k h T : ℕ} {q : Mask m} {d : Fin m} {z : Array m k} {δ : ℝ}

theorem saved_copies (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m) (hk : k ≤ m)
    (hz : Disc (64*Mesh.radius m) (Mesh.cutoff m) z)
    (hd : 0 ≤ δ) (hb : 16 * (T:ℝ) ≤ m * δ^2)
    (I : Finset (Fin m)) (hI : I ⊆ candidates T q) (hi : Independent q I) (d : Fin m) :
    let F := factors q (awards hk z q)
    ∑ u, ∑ v, F u * F v * (∏ i, Letters.grouped d (q i) (u i) (v i)) ≤
      δ ^ I.card * ((∏ s, (4 * budget q s)^(Network.active q s).card) *
        ((m * exp 1)^markCount q * ∏ i, rowWeight m (q i).card)) := by
  intro F
  have hw (s) := award_nn hk z (Network.active q s).card
  have hc (s) : ((Network.active q s).card:ℝ) + ∑ y, (awards hk z q s y)^2 ≤ budget q s :=
    award_budget (Fin.pos d) hk hg hz _
  have ht (u : Words m) :
      ∑ v, F v * (∏ i, Letters.grouped d (q i) (u i) (v i)) ≤
      billOn q univ * ∏ i, leg d (q i) (u i) := by
    let R : Letters.Rows (Symbol m) m := fun i ↦ Letters.grouped d (q i) (u i)
    have hp : Supported d (Network.active q) univ R := by
      intro s _ i hi v hv
      by_contra hn
      exact hv (grouped_pinned d q i _ _ hn s fun e ↦ hi (Parallel.incidence.mpr e)).2
    rw [← (Equiv.piComm (fun (_ : Fin m) (_ : Symbol m) ↦ Fin m)).symm.sum_comp]
    exact Letters.tensor (f := awards hk z q) hw (fun i ↦ grouped_nn _ _ _) hp hc
  have hs : billOn q univ ^ 2 = ∏ s, (4 * budget q s)^(Network.active q s).card := by
    rw [billOn,← prod_pow]
    apply prod_congr rfl
    intro s _
    have hn : 0 ≤ budget q s := le_trans (by positivity) (hc s)
    rw [pow_right_comm,mul_pow,sq_sqrt hn]
    norm_num
  have hn := billOn_nn q univ
  rw [← hs]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (row_cost_explicit d q) (sq_nonneg _)) (pow_nonneg hd I.card))
  apply le_trans _ ((mul_le_mul_of_nonneg_left (saved_net hm hg hk hz hd hb I hI hi d)
    hn).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  simp only [mul_assoc,← mul_sum]
  rw [mul_left_comm (billOn q univ)]
  exact mul_le_mul_of_nonneg_left (ht u) (prod_nonneg fun s _ ↦ solo_nonneg (hw s) _ _)

theorem saved_mass (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m) (hk : k ≤ m)
    (hz : Disc (64*Mesh.radius m) (Mesh.cutoff m) z)
    {f : Placement m h} {c : Centre m k} (hc : CoefficientControl hk d f z c)
    (hd : 0 ≤ δ) (hb : 16 * (T:ℝ) ≤ m * δ^2) (p : Marks m k)
    (I : Finset (Fin m)) (hI : I ⊆ candidates T (pad hk p)) (hi : Independent (pad hk p) I) :
    massSq (vector f z c) p ≤ δ ^ I.card * allMajorant (pad hk p) := by
  by_cases hr : ∀ i, (pad hk p i).card ≠ 1
  · let q := pad hk p
    let F := factors q (awards hk z q)
    have ht := saved_copies hm hg hk hz hd hb I hI hi d
    dsimp only at ht
    rw [← grouped_sum d q (fun u v ↦ F u * F v)] at ht
    rw [← all_algebra (Fin.pos d) _ hr,mul_left_comm]
    apply (padded_energy hk (vector f z c) p (coefficient f z c p) (fun _ ↦ rfl)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    simp only [mul_sum]
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    apply (mul_le_mul_of_nonneg_right (mul_le_mul (hc p u) (hc p v)
      (norm_nonneg _) ((norm_nonneg _).trans (hc p u)))
      (show 0 ≤ gramProduct q u v from prod_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
    rw [mul_mul_mul_comm (allScale _) _ (allScale _),← sq,mul_assoc]
    rfl
  push Not at hr
  obtain ⟨i,hi⟩ := hr
  rw [vector_zero hk p i hi]
  exact mul_nonneg (pow_nonneg hd _) (allMajorant_nn _)

def gain := (decay ^ loss rowCut)⁻¹
theorem gain_pos : 0 < gain := inv_pos.mpr (pow_pos decay_pos _)

def bound (q : Mask m) :=
  (if unusual q then allMajorant q else 0) +
  (if repeated rowCut q then allMajorant q else 0) +
  (decay ^ markCount q)⁻¹ * allMajorant q

theorem bound_nn (q : Mask m) : 0 ≤ bound q := by
  have := allMajorant_nn q
  have := decay_pos
  unfold bound
  split_ifs <;> positivity

theorem disc_masks : ∀ᶠ m : ℕ in atTop, ∀ k h, ∀ hk : k < m, ∀ z : Array m k,
    Disc (64*Mesh.radius m) (Mesh.cutoff m) z → ∀ f : Placement m h,
    ∃ c, ∀ p : Marks m k, massSq (vector f z c) p ≤ bound (pad hk.le p) := by
  have ht : Tendsto (fun m : ℕ ↦ (m:ℝ) * gain^2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (pow_pos gain_pos _)
  filter_upwards [Mesh.growth_large,eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop (16 * (rowCut:ℝ)))] with m hg hm hb k h hk z hz f
  obtain ⟨c,hc⟩ := disc_control hm hg.1 hk hz f
  let d : Fin m := ⟨0,by omega⟩
  refine ⟨c,fun p ↦ ?_⟩
  let q := pad hk.le p
  have hn := allMajorant_nn q
  have hd := decay_pos
  change _ ≤ bound q
  unfold bound
  by_cases he : unusual q ∨ repeated rowCut q
  · have hu := saved_mass hm hg.1 hk.le hz (hc d) gain_pos.le hb p ∅ (empty_subset _)
      (by simp [Independent])
    rw [card_empty,pow_zero,one_mul] at hu
    apply hu.trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    rcases he with he|he
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_right (by split <;> positivity)
    rw [ite_eq_left he]
    exact le_add_of_nonneg_left (by split <;> positivity)
  obtain ⟨I,hI,hi,hq⟩ := private_rows (not_or.mp he).1 (not_or.mp he).2
  apply (saved_mass hm hg.1 hk.le hz (hc d) gain_pos.le hb p I hI hi).trans
  apply le_add_of_nonneg_of_le (by split_ifs <;> positivity)
  apply mul_le_mul_of_nonneg_right _ hn
  rw [gain,inv_pow,← pow_mul,mul_comm (loss rowCut)]
  exact inv_anti₀ (pow_pos hd _) (pow_le_pow_right₀ decay_ge hq)

def levelCost := exp (nonpairRate^2) + twinCost rowCut * exp 1 + exp 1

theorem levelCost_nn : 0 ≤ levelCost := by
  have := twinCost_nn rowCut
  unfold levelCost
  positivity

theorem level_sum : ∀ᶠ m : ℕ in atTop, ∀ A ≤ smallLimit m,
    ∑ q ∈ level m A, bound q ≤ levelCost * (1/2:ℝ)^A := by
  filter_upwards [unusual_sum,twin_sum,plain_moment] with m he ht hp A ha
  have hu := hp A ha _ _ (Subset.refl _) (Masking.level_allocation m A)
  rw [one_mul] at hu
  have hx : ∑ q ∈ level m A, (decay ^ markCount q)⁻¹ * allMajorant q ≤ exp 1 * (1/2:ℝ)^A := by
    apply geometric_sum (by positivity)
    rw [mul_sum]
    apply le_trans _ hu
    apply sum_le_sum
    intro q hq
    rw [(mem_filter.mp hq).2,mul_inv_cancel_left₀ (pow_pos decay_pos A).ne']
  simp only [bound,sum_add_distrib,← sum_filter,levelCost,add_mul]
  exact add_le_add (add_le_add (he A ha) (ht A ha)) hx

end
end
end Sudoku.Rect.Stack.Masks
