module

public import Sudoku.CompressedJets
public import Sudoku.LowCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Clearing denominators of all matching jets at once

At `x = 1/m` let `D` be the product of the normalized falling factorials
of orders six for `m` and `m³`. Multiplying a jet of order `n` by the
`n`-th power of a common scale respects every split in the log recursion.
-/

namespace Sudoku.Mesh.Formula
@[expose] public section
open Finset
variable {J : Type} {m n : ℕ}

def product (f : J → Formula) : List J → Formula
  | [] => 1
  | i :: l => f i * product f l

theorem atX_product (x : ℂ) (f : J → Formula) (l : List J) :
    (product f l).atX x = (l.map fun i ↦ (f i).atX x).prod := by
  induction l <;> simp_all [product]

def byCount [DecidableEq J] (f : ℕ → Formula) (w : List J) :=
  product (fun i ↦ f (w.count i)) w.dedup

theorem atX_byCount [DecidableEq J] (x : ℂ) (f : ℕ → Formula) (w : List J) :
    (byCount f w).atX x = countProduct (fun i ↦ (f i).atX x) w := by
  rw [byCount,atX_product,countProduct,← List.prod_toFinset _ w.nodup_dedup,
    List.toFinset_dedup]

def factors (s i : ℕ) : ℕ → Formula
  | 0 => 1
  | k+1 => (1 - num (i+k) * mono s) * factors s i k

theorem factors_join (x : ℂ) (s i k : ℕ) :
    (factors s 0 i).atX x * (factors s i k).atX x =
      (factors s 0 (i+k)).atX x := by
  induction k with
  | zero => simp [factors]
  | succ k ih =>
    rw [factors,atX_mul,mul_left_comm,ih,← Nat.add_assoc,factors,atX_mul,Nat.zero_add]

noncomputable def invSize (m : ℕ) := (m:ℂ)⁻¹

theorem atX_factors (hm : 0 < m) (s n : ℕ) :
    (factors s 0 n).atX (invSize m) =
      (invSize m ^ s)^n * ((m^s).descFactorial n : ℂ) := by
  induction n with
  | zero => simp [factors]
  | succ n ih =>
    rw [factors,atX_mul,ih,Nat.descFactorial_succ]
    by_cases hn : n ≤ m^s
    · have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simp only [atX_sub,atX_one,atX_mul,atX_num,atX_mono,Nat.zero_add,Nat.cast_mul,
        Nat.cast_sub hn,Nat.cast_pow,invSize,pow_succ,inv_pow]
      field_simp
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hn)]

theorem atX_margin [DecidableEq J] (hm : 0 < m) (s : ℕ) (w : List J) :
    (byCount (factors s 0) w).atX (invSize m) =
      (invSize m ^ s)^w.length * countProduct (fun i ↦ (m^s).descFactorial i) w := by
  simp only [atX_byCount,atX_factors hm,countProduct,prod_mul_distrib,
    prod_pow_eq_pow_sum,List.sum_toFinset_count_eq_length]

def denom := factors 1 0 6 * factors 3 0 6

@[simp] theorem denom_zero : denom.atX 0 = 1 := by
  simp [denom,factors]

def complement (s : ℕ) : ℕ → Formula
  | 0 => 1
  | n+1 => denom.power n * factors (3-s) 0 6 * factors (s+1) (n+1) (6-(n+1))

theorem complement_eq (x : ℂ) {s : ℕ} (hs : s = 0 ∨ s = 2) (hn : n ≤ 6) :
    (complement s n).atX x * (factors (s+1) 0 n).atX x = denom.atX x ^ n := by
  cases n with
  | zero => simp [complement,factors]
  | succ n =>
    rw [complement,atX_mul,atX_mul,atX_power,mul_assoc,mul_comm
      ((factors (s+1) (n+1) _).atX x),factors_join,Nat.add_sub_of_le hn,pow_succ,
      mul_assoc]
    rcases hs with rfl | rfl
    · exact congrArg (_ * ·) (mul_comm _ _ |>.trans (atX_mul x _ _).symm)
    · exact congrArg (_ * ·) (atX_mul x _ _).symm

def matching (s : ℕ) (w : List (Cell 3)) :=
  byCount (factors s 0) (w.map Prod.fst) *
    byCount (factors s 0) (w.map Prod.snd) * complement s w.length

theorem atX_matching (hm : 6 ≤ m) {s : ℕ} (hs : s = 0 ∨ s = 2)
    (w : List (Cell 3)) (hw : w.length ≤ 6) :
    (matching s w).atX (invSize m) =
      ((m:ℂ) * invSize m ^ s * denom.atX (invSize m)) ^ w.length *
        wordMatching m (m^s) w := by
  have hp : 0 < m := by omega
  have hn : w.length ≤ m^(s+1) := hw.trans (hm.trans (Nat.le_self_pow (by omega) _))
  have hd : ((m^(s+1)).descFactorial w.length : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
  rw [matching,atX_mul,atX_mul,atX_margin hp,atX_margin hp,List.length_map,List.length_map,
    mul_pow,← complement_eq _ hs hw,atX_factors hp,wordMatching,← pow_succ']
  have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [← mul_div_assoc,eq_div_iff hd,mul_pow,pow_succ (invSize m),mul_pow]
  simp only [invSize,inv_pow]
  field_simp

end
end Sudoku.Mesh.Formula
