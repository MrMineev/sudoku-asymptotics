module

public import Sudoku.RectangleStack
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

/-! # The forced word and the last-stack formula

Delete word zero. Conversely, complete each symbol's injection to a permutation.
Balance of word zero is forced by the other words. Double count the choices of
the prescribed positions of this word, without completing a Sudoku rectangle.
-/

namespace Sudoku.Rect
@[expose] public section
open Function Finset
open scoped Classical
noncomputable section
variable {m k h : ℕ}

theorem missing (x : Skeleton (k+1)) (s : Symbol (k+1)) (c : Fin (k+1)) :
    (x.val 0).val s = c ↔ ∀ i : Fin k, (x.val i.succ).val s ≠ c := by
  constructor
  · rintro rfl i he
    exact Fin.succ_ne_zero i (x.property s he)
  · intro hn
    obtain ⟨j,hj⟩ := (Finite.injective_iff_bijective.mp (x.property s)).surjective c
    cases j using Fin.cases with
    | zero => exact hj
    | succ i => exact (hn i hj).elim

theorem complete (y : Lists (k+1) k) :
    ∃ x : Skeleton (k+1), ∀ i : Fin k, x.val i.succ = y.val i := by
  choose p hp using fun s ↦ Equiv.Perm.exists_extending_pair Fin.succ
    (fun i ↦ (y.val i).val s) (Fin.succ_injective _) (y.property s)
  have hb : Balance p := by
    intro i
    cases i using Fin.cases with
    | succ i =>
      rw [show (fun s ↦ p s i.succ) = (y.val i).val from funext fun s ↦ hp s i]
      exact (y.val i).property
    | zero =>
      intro c
      let n (i : Fin (k+1)) := Fintype.card (Fibre (fun s ↦ p s i) c)
      have hs : ∑ i, n i = (k+1)^2 := by
        have he (i) : n i = ∑ s, if p s i = c then 1 else 0 := by
          simp [n, Fibre, Fintype.card_subtype]
        have hu (s) : (∑ i, if p s i = c then 1 else 0 : ℕ) = 1 := by
          rw [Equiv.sum_comp (p s) (fun j ↦ if j = c then (1 : ℕ) else 0)]
          simp
        simp_rw [he]
        rw [sum_comm]
        simp [hu, Symbol]
      have ht (i : Fin k) : n i.succ = k+1 := by
        have hb : Balanced (fun s ↦ p s i.succ) := by
          rw [show (fun s ↦ p s i.succ) = (y.val i).val from funext fun s ↦ hp s i]
          exact (y.val i).property
        exact hb c
      rw [Fin.sum_univ_succ] at hs
      simp only [ht, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
      change n 0 = _
      rw [show (k+1)^2 = k+1+k*(k+1) by ring] at hs
      exact Nat.add_right_cancel hs
  exact ⟨sampleEquiv _ ⟨p,hb⟩,fun i ↦ Subtype.ext (funext fun s ↦ hp s i)⟩

abbrev Placement (m h : ℕ) := (Fin h × Fin m) ↪ Symbol m

def Matches (x : X m) (f : Placement m h) := ∀ p, x.val (f p) = p.2

def deleteFirst (f : Placement (k+1) h) :
    {x : Skeleton (k+1) // Matches (x.val 0) f} ≃
      {y : Fin k → X (k+1) // Admissible f y} := by
  refine Equiv.ofBijective (fun x ↦ ⟨fun i ↦ x.val.val i.succ,
    fun s _ _ he ↦ Fin.succ_injective _ (x.val.property s he),
    fun i p ↦ (missing x.val _ _).mp (x.property p) i⟩) ⟨?_,?_⟩
  · intro x y he
    have ht (i : Fin k) : x.val.val i.succ = y.val.val i.succ :=
      congrFun (congrArg Subtype.val he) i
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | succ i => exact ht i
    | zero =>
      apply Subtype.ext
      funext s
      apply (missing x.val _ _).mpr
      intro i
      rw [ht]
      exact (missing y.val _ _).mp rfl i
  · intro y
    obtain ⟨x,hx⟩ := complete (k := k) ⟨y.val,y.property.1⟩
    refine ⟨⟨x,fun p ↦ (missing x _ _).mpr fun i ↦ ?_⟩,Subtype.ext (funext hx)⟩
    rw [hx]; exact y.property.2 i p

def groupEquiv (x : X m) (h : ℕ) :
    {f : Placement m h // Matches x f} ≃
      ((c : Fin m) → (Fin h ↪ Fibre x.val c)) where
  toFun f c := ⟨fun i ↦ ⟨f.val (i,c),f.property (i,c)⟩,
    fun _ _ he ↦ congrArg Prod.fst (f.val.injective (congrArg Subtype.val he))⟩
  invFun g := ⟨⟨fun p ↦ (g p.2 p.1).val, by
    rintro ⟨i,c⟩ ⟨j,d⟩ he
    change (g c i).val = (g d j).val at he
    have hc : c = d := (g c i).property.symm.trans
      ((congrArg x.val he).trans (g d j).property)
    subst d
    exact Prod.ext ((g c).injective (Subtype.ext he)) rfl⟩,fun p ↦ (g p.2 p.1).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem U_last (hh : h ≤ k+1) :
    U (k+1) k h * ((k+1)^2).descFactorial ((k+1)*h) =
      skeletonCount (k+1) * ((k+1).descFactorial h)^(k+1) := by
  let P (x : Skeleton (k+1)) (f : Placement (k+1) h) := Matches (x.val 0) f
  have hc (f : Placement (k+1) h) :
      (∑ x, if P x f then 1 else 0 : ℕ) = U (k+1) k h := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← Fintype.card_subtype]
    exact (Fintype.card_congr (deleteFirst f)).trans (stacks_eq hh f f.injective)
  have hr (x : Skeleton (k+1)) :
      (∑ f, if P x f then 1 else 0 : ℕ) = ((k+1).descFactorial h)^(k+1) := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← Fintype.card_subtype,
      Fintype.card_congr (groupEquiv (x.val 0) h), Fintype.card_pi]
    have he := (x.val 0).property
    unfold Balanced at he
    simp [he]
  calc
    _ = ∑ f : Placement (k+1) h, ∑ x, if P x f then 1 else 0 := by
      simp only [hc, sum_const, card_univ, smul_eq_mul]
      rw [mul_comm]
      simp [Placement, Symbol, Nat.mul_comm h]
    _ = _ := by rw [sum_comm]; simp only [hr, sum_const, card_univ, smul_eq_mul, skeletonCount]

end
end
end Sudoku.Rect
