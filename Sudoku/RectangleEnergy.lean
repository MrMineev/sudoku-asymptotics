module

public import Sudoku.Rectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The rectangle energy removed by a deletion

Index each rectangle by two opposite corners. A deletion loses only
rectangles having at least one corner on the deleted cross.
-/

namespace Sudoku
@[expose] public section
open Finset
noncomputable section
variable {n : ℕ}

def load (A : Square ℂ n) (i j : Fin n) := ∑ k, ∑ l, defect A i k j l

def rectEnergy (A : Square ℂ n) := ∑ i, ∑ j, load A i j

theorem load_nonneg (A : Square ℂ n) (i j : Fin n) : 0 ≤ load A i j :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem rectEnergy_nonneg (A : Square ℂ n) : 0 ≤ rectEnergy A :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ load_nonneg _ _ _

theorem load_skip (A : Square ℂ (n + 1)) (i j : Fin (n + 1)) :
    load A i j = ∑ k, ∑ l, defect A i (skip i k) j (skip j l) := by
  rw [load, sum_skip i]
  have hr (l) : defect A i i j l = 0 := by simp [defect, mul_comm]
  simp only [hr, sum_const_zero, zero_add]
  apply sum_congr rfl
  intro k _
  rw [sum_skip j]
  simp [defect]

private theorem restrict_sum (i j : Fin (n + 1)) (f : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hf : ∀ r c, 0 ≤ f r c) :
    (∑ r, ∑ c, f r c) - ∑ r, ∑ c, f (skip i r) (skip j c) =
      (∑ c, f i c) + ∑ r, f (skip i r) j ∧
    (∑ r, ∑ c, f (skip i r) (skip j c)) ≤ ∑ r, ∑ c, f r c := by
  have h (r) := sum_skip j (f (skip i r))
  rw [sum_skip i]
  simp_rw [h]
  rw [sum_add_distrib]
  constructor
  · ring
  · linarith [sum_nonneg (s := univ) (fun c _ ↦ hf i c),
      sum_nonneg (s := univ) (fun r _ ↦ hf (skip i r) j)]

private def cross (A : Square ℂ n) (i j : Fin n) :=
  (∑ c, load A i c) + ∑ r, load A r j

private theorem load_loss (A : Square ℂ (n + 1)) (i j : Fin (n + 1)) :
    rectEnergy A - (∑ r, ∑ c, load A (skip i r) (skip j c)) ≤ cross A i j := by
  rw [rectEnergy, (restrict_sum i j _ (load_nonneg A)).1, cross, sum_skip i (fun r ↦ load A r j)]
  linarith [load_nonneg A i j]

private theorem load_restrict (A : Square ℂ (n + 1)) (i j : Fin (n + 1)) (r c : Fin n) :
    load (minor A i j) r c ≤ load A (skip i r) (skip j c) :=
  (restrict_sum i j (fun k l ↦ defect A (skip i r) k (skip j c) l)
    (fun _ _ ↦ sq_nonneg _)).2

theorem energy_minor (A : Square ℂ (n + 1)) (i j : Fin (n + 1)) :
    rectEnergy (minor A i j) ≤ rectEnergy A :=
  (sum_le_sum (s := univ) fun r _ ↦ sum_le_sum (s := univ) fun c _ ↦
    load_restrict A i j r c).trans (restrict_sum i j _ (load_nonneg A)).2

private theorem sum_flip {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (α × α))) (t := (univ : Finset (β × β)))
      (f := fun x y ↦ f x.1 x.2 y.1 y.2))

private theorem energy_loss (A : Square ℂ (n + 1)) (i j : Fin (n + 1)) :
    rectEnergy A - rectEnergy (minor A i j) ≤ 2 * cross A i j := by
  let f (r c : Fin (n + 1)) (k l : Fin n) := defect A r (skip i k) c (skip j l)
  have h (r c) : (∑ k, ∑ l, f r c k l) ≤ load A r c :=
    (restrict_sum i j (fun k l ↦ defect A r k c l) (fun _ _ ↦ sq_nonneg _)).2
  have ht := (restrict_sum i j (fun r c ↦ ∑ k, ∑ l, f r c k l)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).1
  have he : (∑ r, ∑ c, ∑ k, ∑ l, f r c k l) = ∑ k, ∑ l, load A (skip i k) (skip j l) := by
    rw [sum_flip f]
    simp only [f, load, defect, mul_comm]
  rw [he] at ht
  change (∑ k, ∑ l, load A (skip i k) (skip j l)) - rectEnergy (minor A i j) = _ at ht
  have hu : (∑ k, ∑ l, load A (skip i k) (skip j l)) - rectEnergy (minor A i j) ≤ cross A i j := by
    rw [ht, cross, sum_skip i (fun r ↦ load A r j)]
    exact add_le_add (sum_le_sum fun c _ ↦ h i c)
      ((sum_le_sum fun r _ ↦ h (skip i r) j).trans (le_add_of_nonneg_left (load_nonneg A i j)))
  linarith [load_loss A i j]

theorem loss_bound {A : Square ℂ (n + 1)} (ha : UnitPhase A) (i j : Fin (n + 1)) :
    rectEnergy A - rectEnergy (minor A i j) ≤ 16 * ((n + 1 : ℕ) : ℝ) ^ 3 := by
  have h (r c) : load A r c ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * 4 := by
    apply (sum_le_sum (s := univ) fun k _ ↦ sum_le_sum (s := univ) fun l _ ↦
      defect_le ha r k c l).trans
    apply le_of_eq; simp; ring
  apply (energy_loss A i j).trans
  unfold cross
  apply (mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum (s := univ) fun c _ ↦ h i c)
    (sum_le_sum (s := univ) fun r _ ↦ h r j)) (by norm_num : (0 : ℝ) ≤ 2)).trans
  apply le_of_eq; simp; ring

theorem loss_sum (A : Square ℂ (n + 1)) :
    (∑ i, ∑ j, (rectEnergy A - rectEnergy (minor A i j))) ≤
      4 * ((n + 1 : ℕ) : ℝ) * rectEnergy A := by
  apply (sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦
    energy_loss A i j).trans
  simp only [cross, ← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, rectEnergy]
  rw [sum_comm (f := fun j i ↦ load A i j)]
  exact le_of_eq (by ring)

end
end
end Sudoku
