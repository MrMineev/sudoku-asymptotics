module

public import Sudoku.StarBound

/-! # Colour stabilizers and insertion of a position -/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Finset Equiv Equiv.Perm Function
open scoped Classical
noncomputable section
variable {m : ℕ} {a b : Symbol m} {S D : Positions m} {σ τ : Perm (Symbol m)}

abbrev Paint (m : ℕ) := Symbol m → Fin m

def inside (S : Positions m) := fixing Sᶜ

theorem mem_inside : σ ∈ inside S ↔ ∀ i ∉ S, σ i = i := by
  simp [inside,mem_fixing]

theorem inside_maps (h : σ ∈ inside S) (ha : a ∈ S) : σ a ∈ S := by
  by_contra hn
  exact hn ((σ.injective (mem_inside.mp h _ hn)).symm ▸ ha)

theorem inside_inv (h : σ ∈ inside S) : σ⁻¹ ∈ inside S :=
  mem_inside.mpr fun i hi ↦ σ.symm_apply_eq.mpr (mem_inside.mp h i hi).symm

theorem inside_mul (h : σ ∈ inside S) (k : τ ∈ inside S) : σ * τ ∈ inside S :=
  mem_inside.mpr fun i hi ↦ by rw [Perm.mul_apply,mem_inside.mp k i hi,mem_inside.mp h i hi]

theorem inside_insert (h : τ ∈ inside S) (hb : b ∈ insert a S) :
    swap a b * τ ∈ inside (insert a S) := by
  apply mem_inside.mpr
  intro i hi
  rw [Perm.mul_apply,mem_inside.mp h i (fun e ↦ hi (mem_insert_of_mem e)),
    swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (mem_insert_self _ _) hi).symm
      (ne_of_mem_of_not_mem hb hi).symm]

theorem inside_remove (h : σ ∈ inside (insert a S)) : swap a (σ a) * σ ∈ inside S := by
  apply mem_inside.mpr
  intro i hi
  rw [Perm.mul_apply]
  by_cases e : i = a
  · rw [e,swap_apply_right]
  have hf := mem_inside.mp h i (by simp [hi,e])
  rw [hf,swap_apply_of_ne_of_ne e (fun he ↦ e (σ.injective (hf.trans he)))]

theorem inside_split {R : Type} [AddCommMonoid R] (ha : a ∉ S) (f : Perm (Symbol m) → R) :
    ∑ σ ∈ inside (insert a S), f σ =
      ∑ b ∈ insert a S, ∑ τ ∈ inside S, f (swap a b * τ) := by
  rw [← sum_product']
  symm
  apply sum_bij' (fun p _ ↦ swap a p.1 * p.2) (fun σ _ ↦ (σ a,swap a (σ a) * σ))
  · exact fun p hp ↦ inside_insert (mem_product.mp hp).2 (mem_product.mp hp).1
  · exact fun σ h ↦ mem_product.mpr ⟨inside_maps h (mem_insert_self _ _),inside_remove h⟩
  · intro p hp
    rw [Perm.mul_apply,mem_inside.mp (mem_product.mp hp).2 a ha,swap_apply_left,
      ← mul_assoc,swap_mul_self,one_mul]
  · intro σ _
    rw [← mul_assoc,swap_mul_self,one_mul]
  · exact fun _ _ ↦ rfl

theorem inside_card (S : Positions m) : (inside S).card = S.card.factorial := by
  induction S using Finset.induction_on with
  | empty =>
    have h : inside (∅ : Positions m) = {1} := by
      ext σ
      simp [mem_inside,Perm.ext_iff]
    simp [h]
  | @insert a S ha ih =>
    simpa [ha,ih,Nat.factorial_succ] using inside_split ha (fun _ ↦ (1:ℕ))

def stabilizer (S : Positions m) (c : Paint m) :=
  (inside S).filter fun σ : Perm (Symbol m) ↦ c ∘ σ = c

def pool (S : Positions m) (c : Paint m) := ∑ σ ∈ stabilizer S c, move σ

theorem pool_empty (c : Paint m) : pool ∅ c = 1 := by
  have h : stabilizer ∅ c = {1} := by
    ext σ
    simp only [stabilizer,mem_filter,mem_inside,mem_singleton]
    exact ⟨fun h ↦ Perm.ext fun i ↦ h.1 i (notMem_empty _),by rintro rfl; simp⟩
  rw [pool,h,sum_singleton,move_one]

theorem fixed_insert (ha : a ∉ S) (h : τ ∈ inside S) (c : Paint m) (j : Fin m) :
    update c a j ∘ (swap a b * τ) = update c a j ↔
      update c a j b = j ∧ c ∘ τ = c := by
  have ht := mem_inside.mp h a ha
  have he : update c a j ∘ τ = update c a j ↔ c ∘ τ = c := by
    simp only [funext_iff,Function.comp_apply]
    constructor <;> intro H i <;> by_cases hi : i = a
    · rw [hi,ht]
    · simpa [update_of_ne hi,update_of_ne (show τ i ≠ a from fun e ↦ hi
        (τ.injective (e.trans ht.symm)))] using H i
    · rw [hi,ht]
    · rw [update_of_ne (show τ i ≠ a from fun e ↦ hi (τ.injective (e.trans ht.symm))),
        update_of_ne hi,H i]
  have hu (hb : update c a j b = j) : update c a j ∘ (swap a b * τ) = update c a j ∘ τ := by
    funext i
    simp only [Function.comp_apply,Perm.mul_apply,swap_apply_def]
    split_ifs <;> grind [update_self]
  constructor
  · intro e
    have hb := congrFun e a
    simp only [Function.comp_apply,Perm.mul_apply,ht,swap_apply_left,update_self] at hb
    exact ⟨hb,he.mp ((hu hb).symm.trans e)⟩
  exact fun ⟨hb,hc⟩ ↦ (hu hb).trans (he.mpr hc)

theorem pool_insert (ha : a ∉ S) (c : Paint m) :
    ∑ j : Fin m, pool (insert a S) (update c a j) =
      ((m:ℝ) • (1 : Kernel m) + spokes a S) * pool S c := by
  have he (j : Fin m) :
      pool (insert a S) (update c a j) = ∑ b ∈ insert a S,
        if update c a j b = j then move (swap a b) * pool S c else 0 := by
    rw [pool,stabilizer,sum_filter,inside_split ha]
    apply sum_congr rfl
    intro b _
    rw [pool,stabilizer,sum_filter,Finset.mul_sum]
    split <;> rename_i hb
    · apply sum_congr rfl
      intro τ ht
      simp only [fixed_insert ha ht,hb,true_and,move_mul,mul_ite,Matrix.mul_zero]
    apply sum_eq_zero
    intro τ ht
    simp only [fixed_insert ha ht,hb,false_and,ite_false]
  simp only [he]
  rw [sum_comm,sum_insert ha,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
    spokes,Finset.sum_mul]
  congr 1
  · simp only [update_self,ite_true,show swap a a = (1 : Perm (Symbol m)) from swap_self _,
      move_one,Matrix.one_mul,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  apply sum_congr rfl
  intro b hb
  simp [update_of_ne (ne_of_mem_of_not_mem hb ha)]

end
end
end Sudoku.SymbolAction
