module

public import Sudoku.ParallelDrop

/-! # Uniform exponential tails for parallel edges at prescribed margins -/

namespace Sudoku.Network.Parallel
@[expose] public section
open Finset Masking
open scoped Classical
noncomputable section
variable {m T A q D : ℕ} {P : Finset (Mask m)} {t : Fin m → ℕ} {k : Symbol m → ℕ}

theorem covers {α β : Type} [Fintype β] (S : Finset α) (f : α → β → Prop) :
    (S.filter fun x ↦ ∃ y, f x y).card ≤ ∑ y, (S.filter fun x ↦ f x y).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  split
  · rename_i h
    obtain ⟨y,hy⟩ := h
    exact le_trans (by simp [hy]) (single_le_sum (f := fun b ↦ if f x b then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ y))
  exact Nat.zero_le _

theorem witnesses (h : ∀ p ∈ P, q ≤ (twins T p).card) :
    q * count P t k ≤ ∑ s, ∑ i, ∑ j, ∑ r,
      count (P.filter fun p ↦ DoubleEdge T p i j s r) t k := by
  have hs : q * P.card ≤ ∑ s, ∑ i, ∑ j, ∑ r,
      (P.filter fun p ↦ DoubleEdge T p i j s r).card := by
    apply le_trans (b := ∑ p ∈ P, (twins T p).card)
    · simpa [mul_comm] using sum_le_sum h
    simp only [twins,card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro s _
    simp only [← card_filter]
    apply le_trans _ ((covers P (fun p i ↦ ∃ j r, DoubleEdge T p i j s r)).trans ?_)
    · exact le_of_eq (by congr 2)
    apply sum_le_sum
    intro i _
    apply le_trans _ ((covers P (fun p j ↦ ∃ r, DoubleEdge T p i j s r)).trans ?_)
    · exact le_of_eq (by congr 2)
    apply sum_le_sum
    intro j _
    apply le_trans _ (covers P (fun p r ↦ DoubleEdge T p i j s r))
    exact le_of_eq (by congr 2)
  simp only [count,← sum_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)

theorem four_factorial (A : ℕ) :
    (A-4).factorial * A^4 ≤ A.factorial * 256 := by
  by_cases ha : 4 ≤ A
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Nat.add_comm 4,Nat.add_sub_cancel]
    simp only [Nat.factorial_succ]
    ring_nf
    omega
  interval_cases A <;> decide

def threshold (T D : ℕ) := 1024*T^2*D + 1

theorem tail (q : ℕ) (hf : P ⊆ family t k) (ht : ∑ i, t i = A) (hk : ∑ s, k s = A)
    (h : ∀ p ∈ P, threshold T D + 4*T*q ≤ (twins T p).card) :
    count P t k * D^q ≤ A.factorial := by
  induction q generalizing P t k A with
  | zero =>
    rw [pow_zero,mul_one]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card hf)))
      (family_bound ht hk)
  | succ q ih =>
    have he (s i j r) :
        count (P.filter fun p ↦ DoubleEdge T p i j s r) t k * D^q ≤
          (A-4).factorial * (4*T^2) * t i * t j * k s * k r := by
      let S := P.filter fun p ↦ DoubleEdge T p i j s r
      change count S t k * _ ≤ _
      rcases S.eq_empty_or_nonempty with hz | hp
      · simp [hz,count]
      obtain ⟨Q,u,v,hf',hu,hv,hc,hd⟩ := remove_edge hp ((filter_subset _ _).trans hf) ht hk
        (fun x hx ↦ (mem_filter.mp hx).2)
      have hx : count Q u v * D^q ≤ (A-4).factorial := by
        apply ih hf' (by omega) (by omega)
        intro y hy
        obtain ⟨x,hx,hd'⟩ := hd y hy
        have ha := h x (mem_filter.mp hx).1
        rw [mul_add,mul_one] at ha
        omega
      apply (Nat.mul_le_mul_right _ hc).trans
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (k r) (Nat.mul_le_mul_right
        (k s) (Nat.mul_le_mul_right (t j) (Nat.mul_le_mul_right (t i)
          (Nat.mul_le_mul_right (4*T^2) hx)))))
    have hb := sum_le_sum (s := univ) fun s _ ↦ sum_le_sum (s := univ) fun i _ ↦
      sum_le_sum (s := univ) fun j _ ↦ sum_le_sum (s := univ) fun r _ ↦ he s i j r
    have hw := witnesses (t := t) (k := k) (T := T) (P := P)
      (q := threshold T D) (fun x hx ↦ le_trans (Nat.le_add_right ..) (h x hx))
    simp only [← sum_mul,← mul_sum,hk,ht] at hb
    have hh := (Nat.mul_le_mul_right _ hw).trans hb
    apply Nat.le_of_mul_le_mul_left _ (by unfold threshold; omega : 0 < threshold T D)
    rw [pow_succ,← mul_assoc,← mul_assoc]
    apply (Nat.mul_le_mul_right D hh).trans
    apply le_trans (b := (A-4).factorial * A^4 * (4*T^2*D))
    · exact le_of_eq (by ring)
    apply (Nat.mul_le_mul_right _ (four_factorial A)).trans
    unfold threshold
    ring_nf
    omega

end
end
end Sudoku.Network.Parallel
