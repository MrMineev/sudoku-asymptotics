module

public import Sudoku.Fourier

/-! # The block permanent as a sum over pairs of allocations

Fix the total number of labelled samples at `m³`. Conditioning both labels
of every sample on their margins leaves the block counts of a permutation.
-/

namespace Sudoku
@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section
variable {m : ℕ}

abbrev Slots (m : ℕ) := Fin m × Symbol m
abbrev Allocation (m : ℕ) := Slots m → Fin m

theorem card_slots (m : ℕ) : Fintype.card (Slots m) = m ^ 3 := by
  simp [Slots, Symbol, pow_succ']

def frequency (x : Allocation m) (i : Fin m) := Fintype.card {s // x s = i}
def EqualMargins (x : Allocation m) := ∀ i, frequency x i = m ^ 2

def blockMatrix (z : Cell m → ℂ) : Matrix (Slots m) (Slots m) ℂ :=
  Matrix.of fun r s ↦ z (s.1, r.1)

def blockAverage (z : Cell m → ℂ) := (blockMatrix z).permanent / (m ^ 3).factorial

section
variable {α β : Type} {d : ℕ}

private def label (σ : α ≃ β × Fin d) : α → β := fun s ↦ (σ s).1

private abbrev Labellings (x : α → β) (d : ℕ) := (i : β) → {s // x s = i} ≃ Fin d

private def order (σ : α ≃ β × Fin d) : Labellings (label σ) d := fun i ↦
  { toFun := fun s ↦ (σ s.val).2
    invFun := fun k ↦ ⟨σ.symm (i, k), by simp [label]⟩
    left_inv := by
      intro s
      apply Subtype.ext
      apply σ.injective
      rw [apply_symm_apply]
      exact Prod.ext s.property.symm rfl
    right_inv := fun k ↦ congrArg Prod.snd (σ.apply_symm_apply (i, k)) }

private def lifts (x : α → β) (d : ℕ) : {σ : α ≃ β × Fin d // label σ = x} ≃ Labellings x d where
  toFun σ := σ.property ▸ order σ.val
  invFun p := ⟨(sigmaFiberEquiv x).symm.trans
    ((sigmaCongrRight p).trans (sigmaEquivProd _ _)), rfl⟩
  left_inv := by
    rintro ⟨σ, rfl⟩
    apply Subtype.ext
    apply Equiv.ext
    intro s
    rfl
  right_inv := by
    intro p
    funext i
    apply Equiv.ext
    rintro ⟨s, rfl⟩
    rfl

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private theorem lift_count (x : α → β) (d : ℕ) :
    Fintype.card {σ : α ≃ β × Fin d // label σ = x} =
      if ∀ i, Fintype.card {s // x s = i} = d then d.factorial ^ Fintype.card β else 0 := by
  rw [Fintype.card_congr (lifts x d)]
  split
  · next hx =>
      have h (i : β) : Fintype.card ({s // x s = i} ≃ Fin d) = d.factorial := by
        let e : {s // x s = i} ≃ Fin d := Fintype.equivOfCardEq
          ((hx i).trans (Fintype.card_fin _).symm)
        rw [Fintype.card_equiv e, hx i]
      simp [Labellings, Fintype.card_pi, h]
  · next hx =>
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun p ↦ hx fun i ↦ (Fintype.card_congr (p i)).trans (Fintype.card_fin _)⟩

theorem uniform_allocation_count (e : α ≃ β × Fin d) :
    (∑ x : α → β, if ∀ i, Fintype.card {s // x s = i} = d then 1 else 0) *
      d.factorial ^ Fintype.card β = (Fintype.card α).factorial := by
  rw [← Fintype.card_equiv e, ← Fintype.card_congr (sigmaFiberEquiv
    (label (α := α) (β := β) (d := d))), Fintype.card_sigma, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [lift_count]
  split <;> simp

end

private theorem lift_sum (f : Allocation m → ℂ) :
    ∑ σ : Perm (Slots m), f (label σ) =
      ((m ^ 2).factorial : ℂ) ^ m * ∑ x, if EqualMargins x then f x else 0 := by
  rw [← Fintype.sum_fiberwise (fun σ : Perm (Slots m) ↦ label σ) (fun σ ↦ f (label σ)), mul_sum]
  apply sum_congr rfl
  intro x _
  trans ∑ _σ : {σ : Perm (Slots m) // label σ = x}, f x
  · exact sum_congr rfl fun σ _ ↦ congrArg f σ.property
  rw [sum_const, card_univ, lift_count, nsmul_eq_mul]
  simp only [EqualMargins, frequency, Fintype.card_fin]
  by_cases h : ∀ i, Fintype.card {s // x s = i} = m ^ 2 <;> simp [h]

def marginSum (z : Cell m → ℂ) : ℂ :=
  ∑ x : Allocation m, if EqualMargins x then
    ∑ y : Allocation m, if EqualMargins y then ∏ s, z (x s, y s) else 0
    else 0

theorem margin_permanent (z : Cell m → ℂ) :
    ((m ^ 2).factorial : ℂ) ^ (2 * m) * marginSum z =
      ((m ^ 3).factorial : ℂ) * (blockMatrix z).permanent := by
  let F (x y : Allocation m) := ∏ s, z (x s, y s)
  have h (σ : Perm (Slots m)) : ∑ τ : Perm (Slots m), F (label σ) (label τ) =
      (blockMatrix z).permanent := by
    rw [← Equiv.sum_comp (Equiv.mulRight σ) (fun τ ↦ F (label σ) (label τ))]
    unfold Matrix.permanent
    apply sum_congr rfl
    intro τ _
    exact Equiv.prod_comp σ (fun s ↦ z (s.1, (τ s).1))
  have ht := sum_congr (s₁ := univ) rfl fun σ _ ↦ h σ
  rw [lift_sum (fun x ↦ ∑ τ : Perm (Slots m), F x (label τ)),
    sum_const, card_univ, Fintype.card_perm, card_slots, nsmul_eq_mul] at ht
  rw [← ht, two_mul, pow_add, mul_assoc]
  congr 1
  rw [marginSum, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [lift_sum (F x)]
  split <;> simp [F]

end
end
end Sudoku
