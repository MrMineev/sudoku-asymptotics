module

public import Sudoku.Bands

/-! # Two ways to sample a skeleton

Permutations indexed by symbols give the balance probability. Relabelling
these symbols simultaneously gives uniform one-word marginals. -/

namespace Sudoku
@[expose] public section
open Finset
open scoped Classical
noncomputable section

variable {m : ℕ}

abbrev Sample (m : ℕ) := Symbol m → Equiv.Perm (Fin m)
def Balance (p : Sample m) : Prop := ∀ i, Balanced fun s ↦ p s i

def sampleEquiv (m : ℕ) : {p : Sample m // Balance p} ≃ Skeleton m where
  toFun p := ⟨fun i ↦ ⟨fun s ↦ p.val s i, p.property i⟩, fun s ↦ (p.val s).injective⟩
  invFun x := ⟨fun s ↦ Equiv.ofBijective (fun i ↦ (x.val i).val s)
    (Finite.injective_iff_bijective.mp (x.property s)), fun i ↦ (x.val i).property⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ Equiv.ext fun _ ↦ rfl)
  right_inv _ := rfl

def balanceProb (m : ℕ) : ℝ :=
  ((univ.filter (Balance (m := m))).card : ℝ) / Fintype.card (Sample m)

theorem balance_prob (m : ℕ) :
    balanceProb m = (skeletonCount m : ℝ) / (m.factorial : ℝ) ^ (m ^ 2) := by
  have hc : (univ.filter (Balance (m := m))).card = skeletonCount m := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (sampleEquiv m)
  rw [balanceProb, hc, Fintype.card_fun, Fintype.card_perm]
  simp [Symbol]

def relabel (σ : Equiv.Perm (Symbol m)) (x : X m) : X m :=
  ⟨x.val ∘ σ, fun r ↦ (Fintype.card_congr
    (show Fibre (x.val ∘ σ) r ≃ Fibre x.val r from
      σ.subtypeEquiv fun _ ↦ Iff.rfl)).trans (x.property r)⟩

theorem relabel_transitive (x y : X m) : ∃ σ, relabel σ x = y := by
  let order (w : X m) : Orders w := fun r ↦
    Fintype.equivOfCardEq ((w.property r).trans (Fintype.card_fin m).symm)
  refine ⟨(fill y (order y)).trans (fill x (order x)).symm, ?_⟩
  apply Subtype.ext
  funext s
  exact congrArg Prod.fst ((fill x (order x)).apply_symm_apply (fill y (order y) s))

def permuteSkeleton (σ : Equiv.Perm (Symbol m)) : Equiv.Perm (Skeleton m) where
  toFun a := ⟨fun i ↦ relabel σ (a.val i), fun s ↦ a.property (σ s)⟩
  invFun a := ⟨fun i ↦ relabel σ.symm (a.val i), fun s ↦ a.property (σ.symm s)⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext s
    exact congrArg (a.val i).val (σ.apply_symm_apply s)
  right_inv a := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext s
    exact congrArg (a.val i).val (σ.symm_apply_apply s)

def fibreSize (i : Fin m) (x : X m) :=
  (univ.filter fun a : Skeleton m ↦ a.val i = x).card

theorem uniform_marginal (i : Fin m) (x y : X m) :
    fibreSize i x = fibreSize i y := by
  obtain ⟨σ, rfl⟩ := relabel_transitive x y
  unfold fibreSize
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  apply (permuteSkeleton σ).subtypeEquiv
  intro a
  change a.val i = x ↔ relabel σ (a.val i) = relabel σ x
  refine ⟨congrArg (relabel σ), fun h ↦ ?_⟩
  apply Subtype.ext
  funext s
  obtain ⟨t, rfl⟩ := σ.surjective s
  exact congrArg (fun w : X m ↦ w.val t) h

/-- The sum of any centred one-word observable vanishes on a skeleton. -/
theorem sum_marginal_zero (i : Fin m) (f : X m → ℝ) (hf : ∑ x, f x = 0) :
    ∑ a : Skeleton m, f (a.val i) = 0 := by
  let x := xWord (Fintype.equivOfCardEq (by simp [Symbol, Cell, sq]) : Box m)
  rw [← sum_fiberwise univ (fun a : Skeleton m ↦ a.val i)]
  calc
    _ = ∑ y : X m, (fibreSize i x : ℝ) * f y := by
      apply sum_congr rfl
      intro y _
      rw [uniform_marginal i x y, fibreSize, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun a ha ↦ congrArg f (mem_filter.mp ha).2
    _ = 0 := by rw [← mul_sum, hf, mul_zero]

end
end
end Sudoku
