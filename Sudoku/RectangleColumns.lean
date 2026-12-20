module

public import Sudoku.RectangleOrdinary
import Mathlib.Logic.Equiv.Fintype

/-! # Symmetries of the averaged dummy row

Permuting columns also permutes the forbidden symbols. Extend the
permutation of occupied positions to the entire symbol set before
reindexing the product of injection averages.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset Equiv AnalyticWeights
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {f : Placement m h}

def columns (k : ℕ) (σ : Perm (Fin m)) : Perm (Index m k) :=
  prodCongr (.refl _) σ

theorem monomial_columns (σ : Perm (Fin m)) (z : Array m k) (d : Index m k → ℕ) :
    monomial (z ∘ columns k σ) (d ∘ columns k σ) = monomial z d :=
  Equiv.prod_comp (columns k σ) (fun e ↦ z e ^ d e)

theorem margins_columns (σ : Perm (Fin m)) {d : Index m k → ℕ} (hd : Margins h d) :
    Margins h (d ∘ columns k σ) := by
  funext l
  rcases l with r | c
  · exact (Equiv.sum_comp σ (fun j ↦ d (r,j))).trans (congrFun hd (.inl r))
  · exact congrFun hd (.inr (σ c))

theorem psi_columns (σ : Perm (Fin m)) (h : ℕ) (z : Array m k) :
    psi h (z ∘ columns k σ) = psi h z := by
  unfold psi tablePoly
  congr 1
  symm
  refine sum_bij (fun t _ ↦ t ∘ columns k σ) ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _,margins_columns σ (mem_filter.mp ht).2⟩
  · intro t _ u _ he
    exact (columns k σ).surjective.injective_comp_right he
  · intro t ht
    refine ⟨t ∘ columns k σ.symm,mem_filter.mpr ⟨mem_univ _,
      margins_columns σ.symm (mem_filter.mp ht).2⟩,?_⟩
    funext e
    cases e
    simp [columns]
  · intro t _
    have hc : coeff h (t ∘ columns k σ) = coeff h t :=
      Equiv.prod_comp (columns k σ) (fun e ↦ Mesh.coefficient (target m k h e) (counts t e))
    rw [hc]
    exact congrArg _ (monomial_columns σ z (counts t)).symm

theorem permits_columns (σ : Perm (Fin m)) (π : Perm (Symbol m))
    (hp : ∀ i c, π (f (i,c)) = f (i,σ c)) (s : Symbol m) (c : Fin m) :
    permits f s c ↔ permits f (π s) (σ c) := by
  constructor
  · rintro hc ⟨i,d⟩ he hd
    change σ c = d at hd
    subst d
    exact hc (i,c) (π.injective ((hp i c).trans he)) rfl
  · rintro hc ⟨i,d⟩ he hd
    change c = d at hd
    subst d
    exact hc (i,σ c) ((hp i c).symm.trans (congrArg π he)) rfl

theorem generating_columns (σ : Perm (Fin m)) (f : Placement m h) (z : Array m k) :
    generating f (z ∘ columns k σ) = generating f z := by
  let τ : Perm (Fin h × Fin m) := prodCongr (.refl _) σ
  obtain ⟨π,hπ⟩ := Perm.exists_extending_pair f (f ∘ τ) f.injective
    (f.injective.comp τ.injective)
  have hp (i c) : π (f (i,c)) = f (i,σ c) := hπ (i,c)
  rw [generating_product,generating_product,← Equiv.prod_comp π (fun s ↦ factor f s z)]
  apply prod_congr rfl
  intro s _
  let e : Allowed f s ≃ Allowed f (π s) := σ.subtypeEquiv (permits_columns σ π hp s)
  let b := Equiv.embeddingCongr (.refl (Fin k)) e
  rw [factor,factor,← Fintype.card_congr b,← Equiv.sum_comp b]
  congr 1
  apply sum_congr rfl
  intro a _
  have ha (i) : (b a i).val = σ (a i).val := rfl
  have hd : entry a = entry (b a) ∘ columns k σ := by
    funext j
    rcases j with ⟨_|i,c⟩ <;>
      simp [entry,columns,ha,← permits_columns σ π hp s]
  rw [hd,monomial_columns]

theorem ratio_columns (σ : Perm (Fin m)) (f : Placement m h) (z : Array m k) :
    ratio f (z ∘ columns k σ) = ratio f z := by
  rw [ratio,ratio,generating_columns,psi_columns]

theorem ordinaryAvg_columns (σ : Perm (Fin m)) (k : ℕ) (f : Placement m h) (a : ℂ)
    (x p : Fin q → ℂ) (v : Fin m → ℂ) :
    ordinaryAvg k f a x p (v ∘ σ) = ordinaryAvg k f a x p v := by
  let τ : Perm (Ordinary m k) := prodCongr (.refl _) σ
  let b : Perm (Ordinary m k → Fin q) := τ.symm.arrowCongr (.refl _)
  let _ : DecidableEq (Ordinary m k) := fun i j ↦ Classical.propDecidable (i = j)
  unfold ordinaryAvg partialAvg
  symm
  apply Fintype.sum_equiv b
  intro t
  have hp : (∏ i, p (b t i)) = ∏ i, p (t i) := Equiv.prod_comp τ (fun i ↦ p (t i))
  have he : slice a (v ∘ σ) (fixCells x univ (b t) 1) =
      slice a v (fixCells x univ t 1) ∘ columns k σ := by
    funext j
    rcases j with ⟨_|i,c⟩ <;> simp [slice,columns,fixCells,b,τ]
  rw [hp,ordinary,ordinary,he,ratio_columns]

theorem ordinaryAvg_scale (hh : h < m) (hk : k < m) (f : Placement m h) (a : ℂ)
    (x p : Fin q → ℂ) (v : Fin m → ℂ) {d : ℂ} (hd : d ≠ 0) :
    ordinaryAvg k f a x p (fun j ↦ v j * d) = ordinaryAvg k f a x p v := by
  unfold ordinaryAvg partialAvg
  apply sum_congr rfl
  intro t _
  have he (z : Ordinary m k → ℂ) : slice a (fun j ↦ v j * d) z =
      shift (.inl none) d (slice a v z) := by
    funext e
    rcases e with ⟨_|i,c⟩ <;> simp [slice,shift,through,mul_comm]
  rw [ordinary,ordinary,he,ratio_invariant hh hk f _ _ hd]

end
end
end Sudoku.Rect
