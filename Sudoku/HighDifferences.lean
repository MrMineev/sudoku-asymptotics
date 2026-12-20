module

public import Sudoku.MarkedRow

/-! # Disjoint swap differences beyond a degree cutoff

The witness can be moved to vanish on any matching away from the reserved
symbols. The moving permutation fixes everything outside those two sets.
-/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section
variable {m t : ℕ} {D : Positions m} {f : X m → ℝ}

theorem Equivariant.transport {A : Kernel m} (h : Equivariant A)
    (σ : Perm (Symbol m)) (f : X m → ℝ) :
    A *ᵥ (f ∘ act σ) = (A *ᵥ f) ∘ act σ := by
  funext x
  exact Fintype.sum_equiv (act σ) _ _ fun y ↦ congrArg (· * f (act σ y)) (h σ x y).symm

theorem swap_fixed (h : ∀ a ∉ D, ∀ b ∉ D, ∀ x, f (act (swap a b) x) = f x)
    (σ : Perm (Symbol m)) (hσ : σ ∈ fixing D) : ∀ x, f (act σ x) = f x := by
  induction σ using (measure (fun σ : Perm (Symbol m) ↦ σ.support.card)).wf.induction with
  | h σ ih =>
    by_cases he : ∀ i, σ i = i
    · rw [show σ = 1 from Perm.ext he]
      intro x
      rfl
    push Not at he
    obtain ⟨a,ha⟩ := he
    have hn : a ∉ D := fun e ↦ ha (mem_fixing.mp hσ a e)
    have hn' : σ a ∉ D := fun e ↦ ha (σ.injective (mem_fixing.mp hσ _ e))
    have hf : swap a (σ a) * σ ∈ fixing D := by
      apply mem_fixing.mpr
      intro i hi
      rw [Perm.mul_apply,mem_fixing.mp hσ i hi,swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem hi hn) (ne_of_mem_of_not_mem hi hn')]
    intro x
    have hx := ih _ (card_support_swap_mul ha) hf (act (swap a (σ a)) x)
    rw [act_mul,act_swap,h a hn _ hn'] at hx
    exact hx

theorem fresh_diff (hf : f ≠ 0) (hz : frame m t *ᵥ f = 0) (hd : D.card ≤ t)
    (ht : t ≤ m^2) :
    ∃ a ∉ D, ∃ b ∉ D, diff a b f ≠ 0 ∧ frame m t *ᵥ diff a b f = 0 := by
  have hu (a b) : frame m t *ᵥ diff a b f = 0 := by
    change frame m t *ᵥ (f ∘ act (swap a b) - f) = 0
    rw [mulVec_sub,(frame_equivariant m t).transport,hz,sub_zero]
    rfl
  by_contra! h
  have he (a) (ha : a ∉ D) (b) (hb : b ∉ D) (x) : f (act (swap a b) x) = f x := by
    apply sub_eq_zero.mp
    have hx : diff a b f = 0 := by
      by_contra hn
      exact h a ha b hb hn (hu a b)
    exact congrFun hx x
  obtain ⟨T,hDT,_,hT⟩ := exists_subsuperset_card_eq (subset_univ D) hd
    (by simpa [Symbol] using ht)
  apply hf
  rw [← frame_zero hz (mem_marks.mpr hT)]
  funext x
  rw [project_apply,← expect_const (fixing_nonempty T) (f x)]
  exact expect_congr rfl fun σ hσ ↦ (swap_fixed he σ
    (mem_fixing.mpr fun i hi ↦ mem_fixing.mp hσ i (hDT hi)) x).symm

def Movable (D : Positions m) (k : ℕ) (f : X m → ℝ) : Prop :=
  ∀ T : Finset (Pair m), T.card = k →
    (∀ p ∈ T, p.1 ≠ p.2 ∧ Disjoint (ends p) D) →
    (T : Set (Pair m)).Pairwise (fun p q ↦ Disjoint (ends p) (ends q)) →
    ∃ σ : Perm (Symbol m),
      (∀ p ∈ T, ∀ w : X m, w.val p.1 = w.val p.2 → f (act σ w) = 0) ∧
      ∀ i, i ∉ D → (∀ p ∈ T, i ∉ ends p) → σ i = i

theorem Movable.step {k : ℕ} (h : Movable D k f) {a b : Symbol m}
    (ha : a ∉ D) (hb : b ∉ D) (hab : a ≠ b) :
    Movable (insert a (insert b D)) (k+1) (diff a b f) := by
  intro T hT ht hp
  obtain ⟨p,hpT⟩ := card_pos.mp (by omega : 0 < T.card)
  have hs (r) (hr : r ∈ T) : a ∉ ends r ∧ b ∉ ends r ∧ Disjoint (ends r) D := by
    simpa only [disjoint_insert_right] using (ht r hr).2
  obtain ⟨σ,hz,hfix⟩ := h (T.erase p) (by rw [card_erase_of_mem hpT,hT,Nat.add_sub_cancel])
    (fun r hr ↦ ⟨(ht r (mem_erase.mp hr).2).1,(hs r (mem_erase.mp hr).2).2.2⟩)
    (fun _ hr _ hq ↦ hp (mem_erase.mp hr).2 (mem_erase.mp hq).2)
  have hfa := hfix a ha (fun r hr ↦ (hs r (mem_erase.mp hr).2).1)
  have hfb := hfix b hb (fun r hr ↦ (hs r (mem_erase.mp hr).2).2.1)
  let τ := swap a p.1 * swap b p.2
  have hτ (i) (hi : i ≠ a) (hi' : i ≠ b) (hn : i ∉ ends p) : τ i = i := by
    simp only [ends,mem_insert,mem_singleton,not_or] at hn
    unfold τ
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne hi' hn.2,
      swap_apply_of_ne_of_ne hi hn.1]
  have hpa := (hs p hpT).1
  simp only [ends,mem_insert,mem_singleton,not_or] at hpa
  have h₁ : (τ * σ) a = p.1 := by simp [τ,hfa,swap_apply_of_ne_of_ne hab hpa.2]
  have h₂ : (τ * σ) b = p.2 := by
    simp [τ,hfb,swap_apply_of_ne_of_ne (Ne.symm hpa.2) (ht p hpT).1.symm]
  refine ⟨τ * σ,?_,?_⟩
  · intro r hr w hw
    by_cases e : r = p
    · subst r
      have he : (act (τ * σ) w).val a = (act (τ * σ) w).val b := by
        change w.val ((τ * σ) a) = w.val ((τ * σ) b)
        rw [h₁,h₂,hw]
      have hx : act (swap a b) (act (τ * σ) w) = act (τ * σ) w := by
        apply Subtype.ext
        funext i
        change (act (τ * σ) w).val (swap a b i) = _
        rw [swap_apply_def]
        split_ifs <;> grind
      rw [diff,hx,sub_self]
    have hne (i) (hi : i ∈ ends r) : τ i = i :=
      hτ i (ne_of_mem_of_not_mem hi (hs r hr).1)
        (ne_of_mem_of_not_mem hi (hs r hr).2.1) (disjoint_left.mp (hp hr hpT e) hi)
    have hzero (v : X m) (hv : v.val r.1 = v.val r.2) : f (act (τ * σ) v) = 0 := by
      rw [act_mul]
      apply hz r (mem_erase.mpr ⟨e,hr⟩)
      change v.val (τ r.1) = v.val (τ r.2)
      rw [hne _ (by simp [ends]),hne _ (by simp [ends]),hv]
    rw [diff,← act_mul,hzero w hw,sub_zero]
    have he : τ * σ * swap a b = swap p.1 p.2 * (τ * σ) := by
      rw [mul_swap_eq_swap_mul,h₁,h₂]
    rw [he,act_mul]
    apply hzero
    have hh (i) (hi : i ∈ ends r) : swap p.1 p.2 i = i := by
      have hx := disjoint_left.mp (hp hr hpT e) hi
      simp only [ends,mem_insert,mem_singleton,not_or] at hx
      exact swap_apply_of_ne_of_ne hx.1 hx.2
    change w.val (swap p.1 p.2 r.1) = w.val (swap p.1 p.2 r.2)
    rw [hh _ (by simp [ends]),hh _ (by simp [ends]),hw]
  intro i hi hn
  simp only [mem_insert,not_or] at hi
  rw [Perm.mul_apply,hfix i hi.2.2 (fun r hr ↦ hn r (mem_erase.mp hr).2)]
  exact hτ i hi.1 hi.2.1 (hn p hpT)

theorem high_differences {V : Submodule ℝ (X m → ℝ)} (hv : Stable V)
    (hf : f ∈ V) (hn : f ≠ 0) (hz : frame m t *ᵥ f = 0) (ht : t ≤ m^2)
    (k : ℕ) (hk : 2*k ≤ t+1) :
    ∃ D : Positions m, D.card ≤ 2*k ∧ ∃ g ∈ V, g ≠ 0 ∧ frame m t *ᵥ g = 0 ∧ Movable D k g := by
  induction k with
  | zero =>
    refine ⟨∅,by simp,f,hf,hn,hz,?_⟩
    intro T hT _ _
    rw [card_eq_zero.mp hT]
    exact ⟨1,by simp⟩
  | succ k ih =>
    obtain ⟨D,hD,g,hg,hg',he,hm⟩ := ih (by omega)
    obtain ⟨a,ha,b,hb,hd,hd'⟩ := fresh_diff hg' he (D := D) (by omega) ht
    have hab : a ≠ b := by
      rintro rfl
      apply hd
      funext x
      rw [diff,swap_self]
      exact sub_self _
    refine ⟨insert a (insert b D),?_,_,hv.diff_mem hg a b,hd,hd',hm.step ha hb hab⟩
    exact (card_insert_le _ _).trans (by have := card_insert_le b D; omega)

end
end
end Sudoku.SymbolAction
