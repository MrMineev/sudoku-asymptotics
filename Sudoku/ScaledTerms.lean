module

public import Sudoku.ScaledLog
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Integer expressions for the shape sums -/

namespace Sudoku.Mesh.Formula
@[expose] public section
open Finset
variable {m k n : ℕ}

def total {I : Type} (f : I → Formula) : List I → Formula
  | [] => 0
  | i :: l => f i + total f l

theorem atX_total {I : Type} [DecidableEq I] (x : ℂ) (f : I → Formula)
    {l : List I} (hl : l.Nodup) :
    (total f l).atX x = ∑ i ∈ l.toFinset, (f i).atX x := by
  rw [List.sum_toFinset _ hl]
  clear hl
  induction l <;> simp_all [total]

def momentPoly : ℕ → Formula
  | 0 => 1
  | 1 => 0
  | i+2 => (0 - num (i+1)) * (momentPoly (i+1) + momentPoly i) * mono 1

theorem atX_moment (m n : ℕ) : (momentPoly n).atX (invSize m) = exactMoment m n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [momentPoly,exactMoment]
  | one => simp [momentPoly,exactMoment]
  | more n ih ik =>
    rw [momentPoly,atX_mul,atX_mul,atX_add,ih,ik,exactMoment]
    simp [invSize,div_eq_mul_inv]

def patternPoly (n : ℕ) (p : Fin k → Cell 3) :=
  let a := (labelSet (Prod.fst ∘ p)).card
  let b := (labelSet (Prod.snd ∘ p)).card
  mono (n - (a+b)) * factors 1 0 a * factors 1 0 b

theorem atX_pattern (hm : 6 ≤ m) (h : k*2 ≤ n) (p : Fin k → Cell 3) :
    (patternPoly n p).atX (invSize m) = invSize m ^ n * patternCount m p := by
  have hl (f : Cell 3 → Fin 3) : (labelSet (f ∘ p)).card ≤ k :=
    card_image_le.trans (by simp)
  have he : (labelSet (Prod.fst ∘ p)).card + (labelSet (Prod.snd ∘ p)).card ≤ n := by
    have := hl Prod.fst
    have := hl Prod.snd
    omega
  simp only [patternPoly,atX_mul,atX_mono,atX_factors (by omega : 0 < m),
    pow_one,patternCount]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel he,pow_add,pow_add]
  ring

noncomputable def jetScale (m : ℕ) := invSize m * scale m

def term (r : ℕ) (z : Fin n → Fin k) (p : Fin k → Cell 3) :=
  let w := (List.ofFn (p ∘ z)).reverse
  patternPoly n p * (byCount momentPoly w * logPowers r w)

theorem atX_term (hm : 6 ≤ m) (hn : n ≤ 6) (h : k*2 ≤ n)
    (r : ℕ) (z : Fin n → Fin k) (p : Fin k → Cell 3) :
    (term r z p).atX (invSize m) =
      jetScale m ^ n * (patternCount m p * wordTerm m r (p ∘ z)) := by
  let w := (List.ofFn (p ∘ z)).reverse
  have hw : w.length = n := by simp [w]
  rw [term,atX_mul,atX_pattern hm h,atX_mul,atX_byCount,atX_logPowers hm r w (hw.le.trans hn)]
  simp only [atX_moment,hw,wordTerm,jetScale,mul_pow,w]
  ring

def orders (z : Fin n → Fin k) := Nat.multinomial univ (multiplicityAt z)

theorem orders_eq (z : Fin n → Fin k) :
    (orders z : ℂ) = (n.factorial : ℂ) / orderFactor z := by
  have hp : orderFactor z ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ht : ∑ i, multiplicityAt z i = n := by
    simpa [multiplicityAt] using sum_fiberwise univ z (fun _ ↦ (1:ℕ))
  have he := Nat.multinomial_spec univ (multiplicityAt z)
  rw [ht] at he
  rw [eq_div_iff hp,mul_comm,orderFactor,orders,← Nat.cast_prod,← Nat.cast_mul,he]

def shapeList : (k n : ℕ) → List (Fin n → Fin k)
  | 1, n => if 2 ≤ n then [fun _ ↦ 0] else []
  | 2, 4 => [![0,0,1,1]]
  | 2, 5 => [![0,0,1,1,1], ![0,0,0,1,1]]
  | 2, 6 => [![0,0,1,1,1,1], ![0,0,0,1,1,1], ![0,0,0,0,1,1]]
  | 3, 6 => [![0,0,1,1,2,2]]
  | _, _ => []

def labels : (k : ℕ) → List (Fin k → Fin 3)
  | 1 => [![0]]
  | 2 => [![0,0], ![0,1]]
  | 3 => [![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1], ![0,1,2]]
  | _ => []

def reps (k : ℕ) :=
  (((labels k).product (labels k)).map (fun ab i ↦ (ab.1 i,ab.2 i))).filter
    (fun p ↦ decide (Function.Injective p))

theorem shapeList_spec (hk : k ∈ Icc 1 3) (hn : n ≤ 6) :
    (shapeList k n).Nodup ∧ (shapeList k n).toFinset = shapes k n ∧
      (shapes k n = ∅ ∨ k*2 ≤ n) := by
  obtain ⟨a,b⟩ := mem_Icc.mp hk
  interval_cases k <;> interval_cases n <;> decide +kernel

theorem reps_spec (hk : k ∈ Icc 1 3) :
    (reps k).Nodup ∧ (reps k).toFinset = cellReps k := by
  obtain ⟨a,b⟩ := mem_Icc.mp hk
  interval_cases k <;> decide +kernel

def shapePoly (r n k : ℕ) :=
  total (fun z ↦ num (orders z) * total (term r z) (reps k)) (shapeList k n)

theorem atX_shape (hm : 6 ≤ m) (hk : k ∈ Icc 1 3) (hn : n ≤ 6) (r : ℕ) :
    (shapePoly r n k).atX (invSize m) = jetScale m ^ n * shapeSum m r n k := by
  obtain ⟨hd,he,hs⟩ := shapeList_spec hk hn
  obtain ⟨hr,hp⟩ := reps_spec hk
  rw [shapePoly,atX_total _ _ hd,he,shapeSum]
  rcases hs with h | h
  · simp [h]
  simp only [atX_mul,atX_num,orders_eq,atX_total _ _ hr,hp,atX_term hm hn h,← mul_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [mul_left_comm]

def jet (r n : ℕ) :=
  num 6 * shapePoly r n 1 + num 3 * shapePoly r n 2 + shapePoly r n 3

theorem atX_jet (hm : 6 ≤ m) (hn : n ≤ 6) (r : ℕ) :
    (jet r n).atX (invSize m) = 6 * jetScale m ^ n * shortJet m r n := by
  simp only [jet,atX_add,atX_mul,atX_num,atX_shape hm (by decide : 1 ∈ Icc 1 3) hn,
    atX_shape hm (by decide : 2 ∈ Icc 1 3) hn,atX_shape hm (by decide : 3 ∈ Icc 1 3) hn,shortJet]
  push_cast
  ring

end
end Sudoku.Mesh.Formula
