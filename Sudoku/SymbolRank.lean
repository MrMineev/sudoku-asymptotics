module

public import Sudoku.SymbolPairs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

/-! # Quadratic multiplicity without a classification of representations

Move a nonzero double difference to any two of the disjoint equal-letter
pairs in a witness word. Evaluating each translate on its own translated
witness gives a nonzero diagonal matrix: every other translate still sees
an equal-letter pair, so one of its differences vanishes.
-/

namespace Sudoku.SymbolAction
@[expose] public section
open Finset Equiv Module
open scoped Classical
noncomputable section
variable {m : ℕ}

def Stable (V : Submodule ℝ (X m → ℝ)) : Prop :=
  ∀ f ∈ V, ∀ σ, f ∘ act σ ∈ V

theorem Stable.diff_mem {V : Submodule ℝ (X m → ℝ)} (hv : Stable V)
    {f : X m → ℝ} (hf : f ∈ V) (a b : Symbol m) : diff a b f ∈ V :=
  V.sub_mem (hv f hf (swap a b)) hf

private theorem diff_zero (a b : Symbol m) (f : X m → ℝ) (x : X m)
    (h : x.val a = x.val b) : diff a b f x = 0 := by
  have he : act (swap a b) x = x := by
    apply Subtype.ext
    funext k
    change x.val (swap a b k) = x.val k
    rw [swap_apply_def]
    split_ifs <;> grind
  rw [diff,he,sub_self]

theorem mixed_zero {a b c d : Symbol m} (h : [a,b,c,d].Nodup)
    (f : X m → ℝ) (x : X m) (he : x.val a = x.val b ∨ x.val c = x.val d) :
    diff c d (diff a b f) x = 0 := by
  rcases he with he | he
  · have h' : (act (swap c d) x).val a = (act (swap c d) x).val b := by
      change x.val (swap c d a) = x.val (swap c d b)
      simp at h
      rw [swap_apply_def,swap_apply_def]
      grind
    rw [diff,diff_zero a b f _ h',diff_zero a b f _ he,sub_self]
  exact diff_zero c d _ _ he

private theorem diagonal_bound {K : Type} [Fintype K] {V : Submodule ℝ (X m → ℝ)}
    (g : K → V) (z : K → X m) (hn : ∀ i, (g i).val (z i) ≠ 0)
    (hz : ∀ i j, i ≠ j → (g i).val (z j) = 0) :
    Fintype.card K ≤ finrank ℝ V := by
  suffices LinearIndependent ℝ g from this.fintype_card_le_finrank
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (fun v : V ↦ v.val (z i)) hc
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,
    smul_eq_mul,Submodule.coe_zero,Pi.zero_apply] at he
  rw [sum_eq_single i (fun j _ h ↦ by rw [hz j i h,mul_zero]) (by simp)] at he
  exact (mul_eq_zero.mp he).resolve_right (hn i)

theorem rank_bound {V : Submodule ℝ (X m → ℝ)} (hv : Stable V)
    {f : X m → ℝ} (hf : f ∈ V) (ha : Anonymous f) {x y : X m} (hn : f x ≠ f y)
    {n : ℕ} (hm : 4 + 2*n + m ≤ m^2) : n.choose 2 ≤ finrank ℝ V := by
  obtain ⟨a,b,c,d,h,z,hz⟩ := mixed_swaps ha hn
  let D : Finset (Symbol m) := {a,b,c,d}
  have hd : D.card ≤ 4 := by
    simp at h
    simp [D,h]
  obtain ⟨S,hS,hs,hp⟩ := matching z D n (by omega)
  let K := ↥(powersetCard 2 S)
  let F := diff c d (diff a b f)
  have hF : F ∈ V := hv.diff_mem (hv.diff_mem hf _ _) _ _
  have move (t : K) : ∃ σ : Perm (Symbol m),
      (∀ r ∈ t.val, ∀ w : X m, w.val r.1 = w.val r.2 → F (act σ w) = 0) ∧
      ∀ r ∈ S, r ∉ t.val → ∀ i ∈ ends r, σ i = i := by
    obtain ⟨ht,ht'⟩ := mem_powersetCard.mp t.property
    obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp ht'
    rw [he] at ht
    have h₁ := ht (show p ∈ ({p,q} : Finset _) by simp)
    have h₂ := ht (show q ∈ ({p,q} : Finset _) by simp)
    obtain ⟨σ,h₃,h₄,h₅,h₆,h₇⟩ := move_four h (hs p h₁).1 (hs q h₂).1 (hp h₁ h₂ hpq)
      (hs p h₁).2.2 (hs q h₂).2.2
    refine ⟨σ,?_,?_⟩
    · intro r hr w hw
      apply mixed_zero h
      change w.val (σ a) = w.val (σ b) ∨ w.val (σ c) = w.val (σ d)
      rw [h₃,h₄,h₅,h₆]
      simp only [he,mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact .inl hw
      exact .inr hw
    · intro r hr ht i hi
      simp only [he,mem_insert,mem_singleton,not_or] at ht
      exact h₇ i (disjoint_left.mp (hs r hr).2.2 hi)
        (disjoint_left.mp (hp hr h₁ ht.1) hi) (disjoint_left.mp (hp hr h₂ ht.2) hi)
  choose σ hzero hfix using move
  let g (t : K) : V := ⟨F ∘ act (σ t),hv F hF _⟩
  let w (t : K) := (act (σ t)).symm z
  rw [← hS,← card_powersetCard,← Fintype.card_coe]
  apply diagonal_bound g w
  · intro t
    simpa only [g,w,Function.comp_apply,apply_symm_apply] using (show F z ≠ 0 from hz)
  intro t u htu
  have hsub : ¬ t.val ⊆ u.val :=
    fun ht ↦ htu (Subtype.ext (eq_of_subset_of_card_le ht
      (by rw [(mem_powersetCard.mp u.property).2,(mem_powersetCard.mp t.property).2])))
  obtain ⟨r,hr,hu⟩ := not_subset.mp hsub
  have hr' := (mem_powersetCard.mp t.property).1 hr
  have hi (i) (hi : i ∈ ends r) : (w u).val i = z.val i := by
    change z.val ((σ u).symm i) = z.val i
    rw [show (σ u).symm i = i from (σ u).symm_apply_eq.mpr (hfix u r hr' hu i hi).symm]
  apply hzero t r hr
  rw [hi _ (by simp [ends]),hi _ (by simp [ends])]
  exact (hs r hr').2.1

end
end
end Sudoku.SymbolAction
