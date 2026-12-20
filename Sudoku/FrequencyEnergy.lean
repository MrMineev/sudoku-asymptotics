module

public import Sudoku.PinnedGram

/-! # The marginal-centred Fourier energy at a single frequency -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {δ : ℝ} {z : Cell m → ℂ}

def budget (δ : ℝ) (z : Cell m → ℂ) (a : ℕ) :=
  a + letterBudget δ (centreScale δ) (deviation z) a

def rowCost (d : Fin m) (p : Mask m) := ∏ i, hs (fun j ↦ grouped d (p j)) i

theorem weighted_gram (d : Fin m) (hδ : 0 < δ) (z : Cell m → ℂ) (p : Mask m) :
    ∑ x, ∑ y, requestWeight δ z p x * requestWeight δ z p y *
        (∏ i, |rowGram (p i) (x i) (y i)|) ≤
      (∏ s, (4 * budget δ z (active p s).card)^(active p s).card) * rowCost d p := by
  let f := fun s ↦ letterWeight δ (centreScale δ) z (active p s).card
  have hH : 0 < centreScale δ := by unfold centreScale; positivity
  have hf : ∀ s y, 0 ≤ f s y := by
    intro s y
    unfold f letterWeight Plan.variation
    positivity
  have hb (s : Symbol m) : ((active p s).card : ℝ) + ∑ y, f s y ^ 2 ≤
      budget δ z (active p s).card :=
    add_le_add_right (weight_squares (Fin.pos d) hH δ z _) _
  have ht := two_copies hf (fun i ↦ grouped_nn d (p i)) (grouped_pinned d p)
    (B := fun s ↦ budget δ z (active p s).card) hb
  rw [← grouped_sum d p (fun u v ↦ factors p f u * factors p f v)] at ht
  simpa only [f,restrict_factors,rowCost] using ht

theorem frequency_energy (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (d : Fin m) (p : Mask m) :
    outputEnergy (atFrequency z (marginal z)) p ≤ if Paired p then
      (‖(permMatrix z).permanent‖ ^ (m^2) * (letterCost δ / m)^markCount p)^2 *
      ((∏ s, (4 * budget δ z (active p s).card)^(active p s).card) * rowCost d p)
      else 0 := by
  split
  · apply (energy_le hz _ p).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (weighted_gram d hδ z p) (sq_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    have hu := relative_letter_product hm hz hδ h₁ hp p x
    have hv := relative_letter_product hm hz hδ h₁ hp p y
    apply (mul_le_mul_of_nonneg_right (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
      (prod_nonneg fun i _ ↦ abs_nonneg (rowGram (p i) (x i) (y i)))).trans
    exact le_of_eq (by ring)
  · rename_i h
    have hn := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hp)
    have he (x : Labels m) : atFrequency z (marginal z) p x = 0 :=
      not_ne_iff.mp fun hu ↦ h (paired_of_frequency hn hu)
    simp [outputEnergy,he]

end
end
end Sudoku.Network.Letters
