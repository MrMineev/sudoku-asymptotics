module

public import Sudoku.EdgeContract
import Mathlib.Tactic.Ring

/-! # Simultaneous operator-norm savings on a union of stars

Select one edge per vertex on the left. Each contraction replaces the
right endpoint by a larger tensor. A coordinate from an unprocessed row
still occurs at only one right endpoint. A processed coordinate occurs
at most twice, so the final network has no loops.
-/

namespace Sudoku.Network
@[expose] public section
open Finset Function
open scoped BigOperators
noncomputable section
variable {I J V : Type} [DecidableEq I] [DecidableEq V]
  [Fintype J] [Nonempty J] [Fintype I]
  {A B : Finset V} {f g : V → Tensor I J} {v u : I → V}

private theorem absorb {i j : V} {e : I} (hj : j ∈ B)
    (hl : ∀ k ∈ A, Free (f k) e)
    (hr : ∀ k ∈ B, k ≠ j → Free (g k) e) :
    (𝔼 x, (f i x * ∏ k ∈ A, f k x) * ∏ k ∈ B, g k x) =
      𝔼 x, (∏ k ∈ A, f k x) * ∏ k ∈ B, update g j (contract e (f i) (g j)) k x := by
  rw [← resample e (fun x ↦ (f i x * ∏ k ∈ A, f k x) * ∏ k ∈ B, g k x)]
  apply expect_congr rfl
  intro x _
  have hl' (t : J) : ∏ k ∈ A, f k (update x e t) = ∏ k ∈ A, f k x :=
    prod_congr rfl fun k hk ↦ hl k hk x t
  have hr' (t : J) : ∏ k ∈ B, g k (update x e t) =
      g j (update x e t) * ∏ k ∈ B.erase j, g k x := by
    rw [← mul_prod_erase B _ hj]
    exact congrArg (_ * ·) (prod_congr rfl fun k hk ↦
      hr k (mem_erase.mp hk).2 (mem_erase.mp hk).1 x t)
  have ht : (∏ k ∈ B, update g j (contract e (f i) (g j)) k x) =
      contract e (f i) (g j) x * ∏ k ∈ B.erase j, g k x := by
    rw [← mul_prod_erase B _ hj,update_self]
    exact congrArg (_ * ·) (prod_congr rfl fun k hk ↦ by rw [update_of_ne (mem_erase.mp hk).1])
  rw [ht,contract,expect_mul,mul_expect]
  apply expect_congr rfl
  intro t _
  rw [hl',hr']
  ring

private theorem absorb_norm {i j : V} {e : I} {a : ℝ} (hj : j ∈ B)
    (ha : 0 ≤ a) (hf : FlatBound (f i) e a)
    (hs : ∀ k ≠ e, Free (f i) k ∨ Free (g j) k) :
    ∏ k ∈ B, rms (update g j (contract e (f i) (g j)) k) ≤ a * ∏ k ∈ B, rms (g k) := by
  rw [← mul_prod_erase B _ hj,update_self,← mul_prod_erase B (fun k ↦ rms (g k)) hj,
    ← mul_assoc]
  apply mul_le_mul (rms_contract ha hf hs) _
    (prod_nonneg fun _ _ ↦ rms_nonneg _) (mul_nonneg ha (rms_nonneg _))
  exact le_of_eq (prod_congr rfl fun k hk ↦ by rw [update_of_ne (mem_erase.mp hk).1])

theorem stars (hi : Injective fun e ↦ (v e,u e))
    {a : V → ℝ} (ha : ∀ i ∈ A, 0 ≤ a i)
    (hl : ∀ i ∈ A, ∀ e, v e ≠ i → Free (f i) e)
    (hr : ∀ j ∈ B, ∀ e, u e ≠ j → Free (g j) e)
    (hp : ∀ i ∈ A, ∃ e, v e = i ∧ u e ∈ B ∧ FlatBound (f i) e (a i)) :
    |𝔼 x, (∏ i ∈ A, f i x) * ∏ j ∈ B, g j x| ≤
      (∏ i ∈ A, a i) * ∏ j ∈ B, rms (g j) := by
  have ht (e : I) : ∃ U : Finset V, U.card ≤ 2 ∧ ∀ j ∈ B, j ∉ U → Free (g j) e :=
    ⟨{u e},by simp,fun j hj h ↦ hr j hj e (Ne.symm (by simpa using h))⟩
  have hs (e : I) (_ : v e ∈ A) (j) (hj : j ∈ B) := hr j hj e
  clear hr
  induction A using Finset.induction_on generalizing g with
  | empty => simpa using network B g ht
  | @insert i A hnot ih =>
    have hm := mem_insert_self i A
    obtain ⟨e,he,hj,hf⟩ := hp i hm
    let G := update g (u e) (contract e (f i) (g (u e)))
    have hfree (k) (hk : k ∈ A) : Free (f k) e :=
      hl k (mem_insert_of_mem hk) e (by rw [he]; exact fun h ↦ hnot (h ▸ hk))
    have hsep (k) (hk : k ≠ e) : Free (f i) k ∨ Free (g (u e)) k := by
      by_cases hv : v k = i
      · exact .inr (hs k (hv ▸ hm) _ hj fun hu ↦ hk (hi (Prod.ext (hv.trans he.symm) hu)))
      exact .inl (hl i hm k hv)
    have ht' (k) : ∃ U : Finset V, U.card ≤ 2 ∧ ∀ j ∈ B, j ∉ U → Free (G j) k := by
      by_cases hv : v k = i
      · refine ⟨{u k,u e},(card_insert_le _ _).trans (by simp),?_⟩
        intro j hbj hn
        simp only [mem_insert,mem_singleton,not_or] at hn
        rw [show G j = g j from update_of_ne hn.2 _ _]
        exact hs k (hv ▸ hm) j hbj (Ne.symm hn.1)
      obtain ⟨U,hu,h⟩ := ht k
      refine ⟨U,hu,?_⟩
      intro j hbj hn
      by_cases hje : j = u e
      · subst j
        rw [show G (u e) = _ from update_self _ _ _]
        exact free_contract (.inr ⟨hl i hm k hv,h _ hbj hn⟩)
      rw [show G j = g j from update_of_ne hje _ _]
      exact h j hbj hn
    have hs' (k) (hk : v k ∈ A) (j) (hb : j ∈ B) (hn : u k ≠ j) : Free (G j) k := by
      have h := hs k (mem_insert_of_mem hk) j hb hn
      by_cases hje : j = u e
      · subst j
        rw [show G (u e) = _ from update_self _ _ _]
        exact free_contract (.inr ⟨hl i hm k (fun h ↦ hnot (h ▸ hk)),h⟩)
      rw [show G j = g j from update_of_ne hje _ _]
      exact h
    simp only [prod_insert hnot]
    rw [absorb (e := e) hj hfree (fun k hk hn ↦ hs e (he ▸ hm) k hk hn.symm)]
    apply (ih (fun k hk ↦ ha k (mem_insert_of_mem hk))
      (fun k hk ↦ hl k (mem_insert_of_mem hk))
      (fun k hk ↦ hp k (mem_insert_of_mem hk)) ht' hs').trans
    rw [mul_comm (a i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (absorb_norm hj (ha i hm) hf hsep)
      (prod_nonneg fun k hk ↦ ha k (mem_insert_of_mem hk))

end
end
end Sudoku.Network
