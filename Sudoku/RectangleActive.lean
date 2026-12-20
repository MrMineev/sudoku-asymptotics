module

public import Sudoku.RectangleForced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restrict the stack energy to the bands present in the rectangle -/

namespace Sudoku.Rect
@[expose] public section
open Finset Network Filter Topology
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ}

theorem active_card (f : Fin m → Placement m h) {E : Finset (Cell m)}
    (hn : networkTerm (stackMoments k ∘ f) E ≠ 0) :
    (E.image Prod.fst).card ≤ k := by
  have hi (e : Cell m) (he : e ∈ E) : e.1.val < k := by
    by_contra! hk
    have hj : e.1 ∈ neighbours Prod.snd Prod.fst E e.2 :=
      mem_image_of_mem _ (mem_filter.mpr ⟨he,rfl⟩)
    have hz (x : Cell m → X m) : ∏ j ∈ E.image Prod.snd,
        stackVertex (stackMoments k ∘ f) E j x = 0 := by
      apply prod_eq_zero (mem_image_of_mem Prod.snd he)
      simp only [stackVertex,Function.comp_apply,unused_zero hj hk,Pi.zero_apply]
    exact hn (by simp [networkTerm,hz])
  have ht : (E.image Prod.fst).image Fin.val ⊆ range k := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hi e he)
  simpa only [card_image_of_injective _ Fin.val_injective,card_range] using card_le_card ht

def LocalEnergy (m k h : ℕ) (D : ℝ) :=
  ∃ v : ℕ → ℝ, (∀ f : Placement m h, StackBounds (stackMoments k f) v) ∧
    ∀ a ≤ k, energy v a ≤ ((a:ℝ)/m * D)^2

theorem active_Q (D : ℝ) (hd : 0 ≤ D) :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∀ k h, Feasible m k h → LocalEnergy m k h D →
      |Q m k h - 1| ≤ C / (m:ℝ)^2 := by
  obtain ⟨C,hc⟩ := network_uniform D hd
  refine ⟨C,?_⟩
  filter_upwards [hc] with m hn k h hf he
  obtain ⟨v,hbnd,hen⟩ := he
  exact Q_bound hf fun b ↦ hn (stackMoments k ∘ placement b) v
    (fun j ↦ hbnd _) (fun _ _ h ↦ hen _ (active_card _ h))

def nextWeight (m d : ℕ) := Real.sqrt (adjacent m d)

theorem next_energy (m a : ℕ) : energy (nextWeight m) a = energy (Network.weight m) (a+1) := by
  have hs (d : ℕ) : nextWeight m d ^ 2 = adjacent m d :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold energy
  rw [sum_range_succ' _ (a+1)]
  simp only [weight_zero m 0 (by decide),sq,mul_zero,add_zero,
    Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib]
  simp only [← sq,hs,adjacent,mul_add,sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [sum_range_succ' _ a,sum_range_succ _ a]
  simp [weight_zero m 0 (by decide)]

theorem forced_energy {D : ℝ} (hh : h < k+1) (hd : 0 ≤ D) (hw : W (k+1) ≤ D^2) :
    LocalEnergy (k+1) k h (2*D) := by
  refine ⟨nextWeight (k+1),fun f S hs ↦ Real.le_sqrt_of_sq_le (forced_bound hh f hs),?_⟩
  intro a ha
  by_cases hz : a = 0
  · simp [hz,energy,nextWeight,adjacent,weight_zero _ 0 (by decide),weight_zero _ 1 (by decide)]
  rw [next_energy]
  rw [W_eq_energy] at hw
  apply (restricted_band (Nat.succ_pos k) (weight_zero _) hw (a+1) (Nat.succ_le_succ ha)).trans
  apply pow_le_pow_left₀ (by positivity)
  have hl : (↑(a+1) : ℝ) ≤ a*2 := by exact_mod_cast (show a+1 ≤ a*2 by omega)
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl
    (by positivity : 0 ≤ ((k+1:ℕ):ℝ))) hd).trans_eq
  ring

theorem forced_Q :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∀ k h, k+1 = m → h < m →
      |Q m k h - 1| ≤ C / (m:ℝ)^2 := by
  obtain ⟨B,hB⟩ := W_bounded
  obtain ⟨C,hc⟩ := active_Q (2*Real.sqrt |B|) (by positivity)
  refine ⟨C,?_⟩
  filter_upwards [hc,hB] with m hm hw k h he hh
  subst m
  apply hm k h ⟨hh,Nat.le_succ _,Or.inr (Nat.lt_succ_self _)⟩
  apply forced_energy hh (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (abs_nonneg _)]
  exact hw.trans (le_abs_self _)

end
end
end Sudoku.Rect
