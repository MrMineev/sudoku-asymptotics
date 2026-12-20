module

public import Sudoku.RectangleShapes
public import Sudoku.SupportPatterns
import Mathlib.Tactic.IntervalCases

/-! # Equality patterns with a distinguished dummy row -/

namespace Sudoku.Rect
@[expose] public section
open Mesh Finset
open scoped Classical
noncomputable section
variable {b k l : ℕ}

def sameRows (p : Fin b → Option (Fin k)) (q : Fin b → Option (Fin l)) :=
  (∀ i j, p i = p j ↔ q i = q j) ∧ (∀ i, p i = none ↔ q i = none)

def pin (i : Fin (k+1)) (p : Fin b → Option (Fin k)) : Fin (b+1) → Fin (k+1) :=
  (finSuccEquiv' i).symm ∘ Fin.cons none p

def pinEquiv (b k : ℕ) :
    (Fin (k+1) × (Fin b → Option (Fin k))) ≃ (Fin (b+1) → Fin (k+1)) where
  toFun x := pin x.1 x.2
  invFun y := (y 0,fun i ↦ finSuccEquiv' (y 0) (y i.succ))
  left_inv := by
    rintro ⟨x,p⟩
    simp [pin]
  right_inv y := by
    funext i
    cases i using Fin.cases <;> simp [pin]

theorem same_pin (p : Fin b → Option (Fin k)) (q : Fin b → Option (Fin l))
    (i : Fin (k+1)) (j : Fin (l+1)) :
    sameLabels (pin i p) (pin j q) ↔ sameRows p q := by
  simp only [sameLabels,pin,Function.comp_apply,Equiv.apply_eq_iff_eq,Fin.forall_fin_succ,
    Fin.cons_zero,Fin.cons_succ,sameRows]
  grind

def ordinaryCount (p : Fin b → Option (Fin k)) := (labelSet (pin 0 p)).card - 1

theorem row_count (p : Fin b → Option (Fin k)) (l : ℕ) :
    (∑ q : Fin b → Option (Fin l), if sameRows p q then (1:ℂ) else 0) =
      (l.descFactorial (ordinaryCount p) : ℂ) := by
  have h := label_count (pin 0 p) (l+1)
  rw [← Equiv.sum_comp (pinEquiv b l),Fintype.sum_prod_type] at h
  have he (i : Fin (l+1)) (q : Fin b → Option (Fin l)) :
      sameLabels (pin 0 p) (pinEquiv b l (i,q)) ↔ sameRows p q := same_pin p q 0 i
  have hp : (labelSet (pin 0 p)).card = ordinaryCount p + 1 := by
    have ht : 0 < (labelSet (pin 0 p)).card :=
      card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ 0)⟩
    unfold ordinaryCount
    omega
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hp,
    Nat.succ_descFactorial_succ,Nat.cast_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)) h

def rowReps : (b : ℕ) → Finset (Fin b → Option (Fin 3))
  | 1 => {![none], ![some 0]}
  | 2 => {![none,none], ![none,some 0], ![some 0,none], ![some 0,some 0], ![some 0,some 1]}
  | 3 => {![none,none,none], ![none,none,some 0], ![none,some 0,none],
          ![none,some 0,some 0], ![none,some 0,some 1],
          ![some 0,none,none], ![some 0,none,some 0], ![some 0,none,some 1],
          ![some 0,some 0,none], ![some 0,some 0,some 0], ![some 0,some 0,some 1],
          ![some 0,some 1,none], ![some 0,some 1,some 0], ![some 0,some 1,some 1],
          ![some 0,some 1,some 2]}
  | _ => ∅

theorem rowRep_exists (hb : b ∈ Icc 1 3) (q : Fin b → Option (Fin k)) :
    ∃ p ∈ rowReps b, sameRows p q := by
  obtain ⟨l,u⟩ := mem_Icc.mp hb
  interval_cases b <;> simp [rowReps,sameRows,Fin.forall_fin_succ] <;> grind (splits := 48)

set_option maxHeartbeats 800000 in
theorem rowRep_unique (hb : b ∈ Icc 1 3) {p q : Fin b → Option (Fin 3)}
    (hp : p ∈ rowReps b) (hq : q ∈ rowReps b) (he : sameRows p q) : p = q := by
  obtain ⟨l,u⟩ := mem_Icc.mp hb
  revert p q
  interval_cases b <;>
    simp (config := {maxSteps := 200000}) [rowReps,or_imp,forall_and,sameRows,Fin.forall_fin_succ]

end
end
end Sudoku.Rect
