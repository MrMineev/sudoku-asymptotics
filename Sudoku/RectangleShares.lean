module

public import Sudoku.RectangleSavings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Split each mask's majorant equally among its ordered pairs of occupied rows -/

namespace Sudoku.Rect.Stack.Masks
@[expose] public section
open Finset Network Parallel Equiv Filter
open Network.Disc (heavy repeated)
open scoped Classical
noncomputable section
variable {m k : ℕ}

def occupied (p : Marks m k) := univ.filter fun i ↦ p i ≠ ∅

theorem active_perm (σ : Perm (Fin m)) (q : Mask m) (s : Symbol m) :
    Network.active (q ∘ σ) s = (Network.active q s).map σ.symm.toEmbedding := by
  ext i
  simp [incidence]

theorem twins_perm (T : ℕ) (σ : Perm (Fin m)) (q : Mask m) :
    twins T (q ∘ σ) = twins T q := by
  have hu (τ : Perm (Fin m)) (p : Mask m) : twins T p ⊆ twins T (p ∘ τ) := by
    intro s hs
    obtain ⟨_,i,j,r,h⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_univ _,τ.symm i,τ.symm j,r,τ.symm.injective.ne h.rows,h.cols,
      by simpa using h.left,by simpa using h.right,?_,?_⟩
    · simp [active_perm,h.first]
    simp [active_perm,h.second]
  exact Subset.antisymm (by simpa [Function.comp_def] using hu σ.symm (q ∘ σ)) (hu σ q)

theorem count_perm (σ : Perm (Fin m)) (q : Mask m) : markCount (q ∘ σ) = markCount q :=
  Equiv.sum_comp σ fun i ↦ (q i).card

theorem bound_perm (σ : Perm (Fin m)) (q : Mask m) : bound (q ∘ σ) = bound q := by
  have hr : heavy rowCut (q ∘ σ) = heavy rowCut q :=
    Equiv.sum_comp σ fun i ↦ Network.Disc.excess rowCut (q i).card
  have hu : allMajorant (q ∘ σ) = allMajorant q := by
    have he : (∏ i, Masking.rows m ((q ∘ σ) i).card) = ∏ i, Masking.rows m (q i).card :=
      Equiv.prod_comp σ fun i ↦ Masking.rows m (q i).card
    simp only [allMajorant,Masking.weight,he,count_perm,active_perm,card_map]
  have he : unusual (q ∘ σ) ↔ unusual q := by
    simp only [unusual,count_perm,hr,nonpairs,active_perm,card_map]
  have ht : repeated rowCut (q ∘ σ) ↔ repeated rowCut q := by
    simp only [repeated,count_perm,twins_perm]
  simp only [bound,hu,he,ht,count_perm]

def capped (q : Mask m) := if markCount q ≤ smallLimit m then bound q else 0

theorem capped_nn (q : Mask m) : 0 ≤ capped q := by
  unfold capped
  split
  · exact bound_nn _
  exact le_rfl

theorem capped_sum : ∀ᶠ m : ℕ in atTop, ∑ q : Mask m, capped q ≤ levelCost * 2 := by
  filter_upwards [level_sum] with m h
  simp only [capped,← sum_filter]
  have he : ∀ q ∈ univ.filter (fun q : Mask m ↦ markCount q ≤ smallLimit m),
      markCount q ∈ range (smallLimit m + 1) := fun _ h ↦
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [← sum_fiberwise_of_maps_to he]
  apply le_trans (b := ∑ A ∈ range (smallLimit m + 1), levelCost * (1/2:ℝ)^A)
  · apply sum_le_sum
    intro A ha
    apply le_trans _ (h A (Nat.le_of_lt_succ (mem_range.mp ha)))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ bound_nn _)
    exact fun q hq ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq).2⟩
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ levelCost_nn
  linarith [geom_sum_mul (1/2 : ℝ) (smallLimit m+1),show 0 ≤ (1/2:ℝ)^(smallLimit m+1) by positivity]

def share (q : Mask m) (x : Fin m × Fin m) :=
  if x ∈ (occupied q).offDiag then capped q / (occupied q).offDiag.card else 0

theorem share_nn (q : Mask m) (x) : 0 ≤ share q x := by
  have := capped_nn q
  unfold share
  split <;> positivity

theorem share_sum (q : Mask m) (S : Finset (Fin m)) (hs : occupied q ⊆ S) :
    ∑ x ∈ S.offDiag, share q x =
      if (occupied q).offDiag.Nonempty then capped q else 0 := by
  have he : S.offDiag.filter (fun x ↦ x ∈ (occupied q).offDiag) = (occupied q).offDiag :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (offDiag_mono hs))
  rw [show (∑ x ∈ S.offDiag, share q x) =
    ∑ x ∈ S.offDiag, if x ∈ (occupied q).offDiag then capped q / (occupied q).offDiag.card
      else 0 from rfl,← sum_filter,he,sum_const,nsmul_eq_mul]
  split
  · rename_i h
    have hn : 0 < ((occupied q).offDiag.card:ℝ) := by exact_mod_cast card_pos.mpr h
    exact mul_div_cancel₀ _ hn.ne'
  rename_i h
  simp [not_nonempty_iff_eq_empty.mp h]

def pairMass (x : Fin m × Fin m) := ∑ q : Mask m, share q x

theorem pairMass_eq (x y : Fin m × Fin m) (hx : x.1 ≠ x.2) (hy : y.1 ≠ y.2) :
    pairMass x = pairMass y := by
  let τ := swap x.1 y.1
  have ha : τ x.1 = y.1 := swap_apply_left ..
  have hb : y.1 ≠ τ x.2 := ha ▸ τ.injective.ne hx
  let σ := τ.trans (swap (τ x.2) y.2)
  have h₁ : σ x.1 = y.1 := by simp only [σ,trans_apply,ha,swap_apply_of_ne_of_ne hb hy]
  have h₂ : σ x.2 = y.2 := swap_apply_left ..
  let e : Mask m ≃ Mask m := σ.symm.arrowCongr (Equiv.refl _)
  unfold pairMass
  rw [← e.sum_comp (fun q ↦ share q x)]
  apply sum_congr rfl
  intro q _
  change share (q ∘ σ) x = _
  have hc : (occupied (q ∘ σ)).card = (occupied q).card := by
    simp only [occupied,card_filter]
    exact σ.sum_comp fun i ↦ if q i ≠ ∅ then 1 else 0
  simp only [share,offDiag_card,hc,capped,count_perm,bound_perm,mem_offDiag]
  simp [occupied,h₁,h₂,hx,hy]

theorem pairMass_bound (hm : 2 ≤ m) (hs : ∑ q : Mask m, capped q ≤ levelCost * 2)
    (x : Fin m × Fin m) (hx : x.1 ≠ x.2) :
    pairMass x ≤ 4 * levelCost / (m:ℝ)^2 := by
  have hu : ((univ : Finset (Fin m)).offDiag.card : ℝ) * pairMass x ≤ levelCost * 2 := by
    rw [← nsmul_eq_mul,← sum_const]
    rw [sum_congr rfl (fun y hy ↦ pairMass_eq x y hx (mem_offDiag.mp hy).2.2)]
    unfold pairMass
    rw [sum_comm]
    apply le_trans _ hs
    apply sum_le_sum
    intro q _
    rw [share_sum q _ (subset_univ _)]
    split
    · exact le_rfl
    exact capped_nn _
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [offDiag_card,card_univ,Fintype.card_fin,Nat.cast_sub (Nat.le_mul_of_pos_left m (by omega)),
    Nat.cast_mul] at hu
  have hn : 0 ≤ pairMass x := sum_nonneg fun _ _ ↦ share_nn _ _
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (show (m:ℝ)^2 ≤ 2*(m*m-m : ℝ) by nlinarith) hn]

end
end
end Sudoku.Rect.Stack.Masks
