module

public import Sudoku.RectangleProduct
import Mathlib.Logic.Equiv.Fintype
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic.FieldSimp

/-! # Expanded permanents for one symbol

Choose any injection of the recorded rows into the available letters. Label
the other slots by `none`. Permuting all slots uniformly induces the uniform
injection and keeps the exact multiplicity of the repeated dummy row.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset Function Equiv
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {s : Symbol m}

theorem perm_average {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (b : α ↪ β) (g : (α ↪ β) → ℂ) :
    (∑ a, g a) / Fintype.card (α ↪ β) =
      (∑ σ : Perm β, g (b.trans σ.toEmbedding)) / (Fintype.card β).factorial := by
  let S (a : α ↪ β) := ∑ σ : Perm β, g (a.trans σ.toEmbedding)
  have hc (a : α ↪ β) : S a = S b := by
    obtain ⟨π,hπ⟩ := Perm.exists_extending_pair a b a.injective b.injective
    unfold S
    rw [← Equiv.sum_comp (Equiv.mulRight π)]
    apply sum_congr rfl
    intro σ _
    apply congrArg g
    ext i
    exact congrArg σ (hπ i)
  have hs : (∑ a, S a) = (Fintype.card β).factorial * (∑ a, g a) := by
    unfold S
    rw [sum_comm]
    have he (σ : Perm β) : (∑ a : α ↪ β, g (a.trans σ.toEmbedding)) = ∑ a, g a :=
      Equiv.sum_comp (Equiv.embeddingCongr (.refl α) σ) g
    simp_rw [he]
    rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
  simp_rw [hc] at hs
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  have : Nonempty (α ↪ β) := ⟨b⟩
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
  exact (mul_comm _ _).trans (hs.symm.trans (mul_comm _ _))

def slot {α : Type} (b : Fin k ↪ α) (y : α) : Option (Fin k) :=
  if hy : ∃ i, b i = y then some hy.choose else none

theorem slot_some {α : Type} (b : Fin k ↪ α) (y : α) (i : Fin k) :
    slot b y = some i ↔ b i = y := by
  unfold slot
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he ↦ he ▸ h.choose_spec, fun he ↦ b.injective (h.choose_spec.trans he.symm)⟩
  · rename_i h
    exact iff_of_false (by simp) fun he ↦ h ⟨i,he⟩

theorem entry_slot (b : Fin k ↪ Allowed f s) (c : Allowed f s) (r : Option (Fin k)) :
    entry b (r,c.val) = if r = slot b c then 1 else 0 := by
  have he (i : Fin k) : entry b (some i,c.val) = if some i = slot b c then 1 else 0 := by
    simp only [entry, eq_comm (a := some i), slot_some, Subtype.ext_iff]
  cases r with
  | some i => exact he i
  | none =>
    have ht := entry_total b c.val
    rw [ite_eq_left (show permits f s c.val from c.property)] at ht
    simp_rw [he] at ht
    have hu : (∑ r : Option (Fin k), if r = slot b c then 1 else 0 : ℕ) = 1 := by simp
    rw [Fintype.sum_option] at hu
    exact Nat.add_right_cancel (ht.trans hu.symm)

theorem entry_product (b : Fin k ↪ Allowed f s) (z : Array m k) :
    monomial z (entry b) = ∏ c : Allowed f s, z (slot b c,c.val) := by
  rw [monomial, Fintype.prod_prod_type, prod_comm]
  let g (c : Fin m) := ∏ r : Option (Fin k), z (r,c) ^ entry b (r,c)
  have he : (∏ c, g c) = ∏ c : Allowed f s, g c.val := by
    rw [← prod_subtype (univ.filter (permits f s)) (by intro c; simp [permits]) g]
    symm
    apply prod_subset (filter_subset _ _)
    intro c _ hc
    have hn : ¬ permits f s c := fun he ↦ hc (mem_filter.mpr ⟨mem_univ _,he⟩)
    apply prod_eq_one
    intro r _
    have ht := entry_total b c
    rw [ite_eq_right hn] at ht
    have hz : entry b (r,c) = 0 := by
      cases r with
      | none => omega
      | some i =>
        have := single_le_sum (f := fun j ↦ entry b (some j,c))
          (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        omega
    rw [hz, pow_zero]
  refine he.trans (prod_congr rfl fun c _ ↦ ?_)
  unfold g
  rw [prod_eq_single (slot b c)]
  · simp [entry_slot]
  · intro r _ hr; simp [entry_slot,hr]
  · simp

def expanded (b : Fin k ↪ Allowed f s) (z : Array m k) :
    Matrix (Allowed f s) (Allowed f s) ℂ :=
  Matrix.of fun c r ↦ z (slot b r,c.val)

theorem factor_eq (b : Fin k ↪ Allowed f s) (z : Array m k) :
    factor f s z = (expanded b z).permanent / (Fintype.card (Allowed f s)).factorial := by
  rw [factor, perm_average b, Matrix.permanent]
  apply congrArg (fun x : ℂ ↦ x / (Fintype.card (Allowed f s)).factorial)
  apply sum_congr rfl
  intro σ _
  rw [entry_product, ← Equiv.prod_comp σ]
  apply prod_congr rfl
  intro c _
  have he : slot (b.trans σ.toEmbedding) (σ c) = slot b c := by
    have ht (i) : slot (b.trans σ.toEmbedding) (σ c) = some i ↔ slot b c = some i := by
      rw [slot_some,slot_some]
      exact σ.injective.eq_iff
    cases ha : slot b c with
    | some i => exact (ht i).mpr ha
    | none =>
      cases hb : slot (b.trans σ.toEmbedding) (σ c) with
      | none => rfl
      | some i => cases (ha.symm.trans ((ht i).mp hb))
  rw [he]
  rfl

theorem generating_permanents (hk : k < m) (f : Placement m h) (z : Array m k) :
    ∃ b : Draw f k, generating f z =
      ∏ s, (expanded (b s) z).permanent / (Fintype.card (Allowed f s)).factorial := by
  have he (s : Symbol m) : Nonempty (Fin k ↪ Allowed f s) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, allowed_card]
    split <;> omega
  refine ⟨fun s ↦ (he s).some, ?_⟩
  rw [generating_product]
  exact prod_congr rfl fun s _ ↦ factor_eq (he s).some z

end
end
end Sudoku.Rect
