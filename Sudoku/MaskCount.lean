module

public import Sudoku.AgreementProjection

/-! # Counting masks with fixed row and symbol counts by deleting one incidence -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def family (t : Fin m → ℕ) (k : Symbol m → ℕ) :=
  univ.filter fun p : Mask m ↦ (∀ i, (p i).card = t i) ∧ ∀ s, (active p s).card = k s

def drop (p : Mask m) (i : Fin m) (s : Symbol m) : Mask m :=
  fun j ↦ if j = i then (p j).erase s else p j

def dec {α : Type} (f : α → ℕ) (a : α) := fun j ↦ if j = a then f j - 1 else f j

variable {t : Fin m → ℕ} {k : Symbol m → ℕ}

theorem drop_active (p : Mask m) (i : Fin m) (s r : Symbol m) :
    active (drop p i s) r = if r = s then (active p r).erase i else active p r := by
  ext j
  by_cases hr : r = s <;> simp only [hr,↓reduceIte,active,mem_erase,mem_filter,mem_univ,true_and]
  all_goals by_cases hj : j = i <;> simp [drop,hj,hr]

theorem drop_mem {p : Mask m} {i : Fin m} {s : Symbol m}
    (hp : p ∈ family t k) (hs : s ∈ p i) :
    drop p i s ∈ family (dec t i) (dec k s) := by
  obtain ⟨hr,hc⟩ := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro j
    by_cases h : j = i <;> simp [drop,dec,h,card_erase_of_mem hs,hr]
  · intro r
    have hi : i ∈ active p s := by simp [active,hs]
    by_cases h : r = s <;> simp [drop_active,dec,h,card_erase_of_mem hi,hc]

def hits (t : Fin m → ℕ) (k : Symbol m → ℕ) (i : Fin m) (s : Symbol m) :=
  (family t k).filter fun p ↦ s ∈ p i

theorem hits_le (i : Fin m) (s : Symbol m) :
    (hits t k i s).card ≤ (family (dec t i) (dec k s)).card := by
  apply card_le_card_of_injOn (fun p ↦ drop p i s)
  · intro p hp
    exact drop_mem (mem_filter.mp hp).1 (mem_filter.mp hp).2
  intro p hp q hq he
  funext j
  have h := congrFun he j
  by_cases hj : j = i
  · subst j
    have hu := congrArg (insert s) h
    simpa [drop,insert_erase (mem_filter.mp hp).2,insert_erase (mem_filter.mp hq).2] using hu
  simpa [drop,hj] using h

theorem hits_sum (t : Fin m → ℕ) (k : Symbol m → ℕ) (i : Fin m) :
    ∑ s, (hits t k i s).card = (family t k).card * t i := by
  simp only [hits,card_filter]
  rw [sum_comm]
  simp only [← card_filter,filter_mem_eq_inter,univ_inter]
  exact (sum_congr rfl fun p hp ↦ (mem_filter.mp hp).2.1 i).trans (by simp)

section
variable {α : Type} [Fintype α] {f : α → ℕ} {a : α}

def facts (f : α → ℕ) := ∏ j, (f j).factorial

theorem facts_step (ha : 0 < f a) : facts f = facts (dec f a) * f a := by
  have he : ∏ j ∈ univ.erase a, (f j).factorial =
      ∏ j ∈ univ.erase a, (dec f a j).factorial := by
    apply prod_congr rfl
    intro j hj
    simp [dec,(mem_erase.mp hj).1]
  have hu : (f a).factorial = f a * (f a - 1).factorial := by
    simpa [Nat.sub_add_cancel ha] using Nat.factorial_succ (f a - 1)
  unfold facts
  rw [← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase _ (fun j ↦ (dec f a j).factorial)
    (mem_univ a),he,hu,show dec f a a = f a - 1 by simp [dec]]
  ring

theorem dec_sum (ha : 0 < f a) : ∑ j, dec f a j = (∑ j, f j) - 1 := by
  have he : ∑ j ∈ univ.erase a, dec f a j = ∑ j ∈ univ.erase a, f j := by
    apply sum_congr rfl
    intro j hj
    simp [dec,(mem_erase.mp hj).1]
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ f (mem_univ a),he,
    show dec f a a = f a - 1 by simp [dec]]
  omega

end

theorem family_bound {A : ℕ} (ht : ∑ i, t i = A) (hk : ∑ s, k s = A) :
    (family t k).card * facts t * facts k ≤ A.factorial := by
  induction A generalizing t k with
  | zero =>
    have he : t = 0 := funext fun i ↦ (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp
      ht i (mem_univ _)
    have hf : k = 0 := funext fun s ↦ (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp
      hk s (mem_univ _)
    rw [he,hf]
    simp only [facts,Pi.zero_apply,Nat.factorial_zero,prod_const_one,mul_one]
    apply card_le_one.mpr
    intro p hp q hq
    funext i
    exact (card_eq_zero.mp ((mem_filter.mp hp).2.1 i)).trans
      (card_eq_zero.mp ((mem_filter.mp hq).2.1 i)).symm
  | succ A ih =>
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne (Nat.succ_ne_zero _))
    have hi' := Nat.pos_of_ne_zero hi
    have hu (s : Symbol m) :
        (hits t k i s).card * facts (dec t i) * facts k ≤ A.factorial * k s := by
      by_cases h : 0 < k s
      · rw [facts_step h,← mul_assoc]
        apply Nat.mul_le_mul_right
        apply le_trans _ (ih (t := dec t i) (k := dec k s)
          (by rw [dec_sum hi',ht]; rfl) (by rw [dec_sum h,hk]; rfl))
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hits_le _ _))
      have hz : hits t k i s = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,hs⟩ := mem_filter.mp hp
        apply h
        rw [← (mem_filter.mp hp).2.2 s]
        exact card_pos.mpr ⟨i,by simp [active,hs]⟩
      simp [hz]
    have hb := sum_le_sum (s := univ) fun s _ ↦ hu s
    rw [← sum_mul,← sum_mul,hits_sum,← mul_sum,hk] at hb
    rw [facts_step hi',Nat.factorial_succ]
    convert hb using 1 <;> ring

end
end
end Sudoku.Network.Masking
