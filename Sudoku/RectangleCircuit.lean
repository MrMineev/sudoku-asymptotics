module

public import Sudoku.RectangleDegree
import Mathlib.Tactic.Ring

/-! # Integer circuits for the three unequal-margin matching models -/

namespace Sudoku.Rect
@[expose] public section

inductive Circuit where
  | num : ℕ → Circuit
  | var : Fin 3 → Circuit
  | plus : Circuit → Circuit → Circuit
  | minus : Circuit → Circuit → Circuit
  | times : Circuit → Circuit → Circuit

namespace Circuit
open Finset Mesh

instance : Add Circuit := ⟨plus⟩
instance : Sub Circuit := ⟨minus⟩
instance : Mul Circuit := ⟨times⟩
instance (n : ℕ) : OfNat Circuit n := ⟨num n⟩

def power (a : Circuit) : ℕ → Circuit
  | 0 => 1
  | n+1 => power a n * a

noncomputable def poly : Circuit → Polynomial3
  | num n => n
  | var i => MvPolynomial.X i
  | plus a b => a.poly + b.poly
  | minus a b => a.poly - b.poly
  | times a b => a.poly * b.poly

noncomputable def ev (m k h : ℕ) (a : Circuit) := atPoint m k h a.poly

variable {m k h : ℕ} {J : Type} [DecidableEq J]
variable (m k h) (a b : Circuit)

@[simp] theorem ev_add : (a+b).ev m k h = a.ev m k h + b.ev m k h :=
  map_add (atPoint m k h) _ _
@[simp] theorem ev_sub : (a-b).ev m k h = a.ev m k h - b.ev m k h :=
  map_sub (atPoint m k h) _ _
@[simp] theorem ev_mul : (a*b).ev m k h = a.ev m k h * b.ev m k h :=
  map_mul (atPoint m k h) _ _
@[simp] theorem ev_num (n : ℕ) : (num n).ev m k h = n := by simp [ev,poly]
@[simp] theorem ev_zero : (0 : Circuit).ev m k h = 0 := (ev_num m k h 0).trans Nat.cast_zero
@[simp] theorem ev_one : (1 : Circuit).ev m k h = 1 := (ev_num m k h 1).trans Nat.cast_one
@[simp] theorem ev_power (n : ℕ) : (a.power n).ev m k h = a.ev m k h ^ n := by
  induction n <;> simp_all [power,pow_succ]

def M := var 0
def D := var 1
def T := var 2
def H := M * T
def K := M - D - T
def mean := M * D
def col := M*M - H
def vol := M * col

@[simp] theorem ev_M : M.ev m k h = m := by simp [ev,M,poly,atPoint,point]
@[simp] theorem ev_D : D.ev m k h = gap m k h := by simp [ev,D,poly,atPoint,point]
@[simp] theorem ev_T : T.ev m k h = fraction m h := by simp [ev,T,poly,atPoint,point]

variable {m k h a b}

theorem ev_H (hh : h < m) (k : ℕ) : H.ev m k h = h := by
  have hp : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [H,fraction,mul_div_cancel₀ _ hp]

theorem ev_K (hh : h < m) (hk : k < m) : K.ev m k h = k := by
  simp [K,gap_eq hh hk]; ring

theorem ev_mean (hh : h < m) (k : ℕ) : mean.ev m k h = rowMean m k h := by
  have hp : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [mean,gap,mul_div_cancel₀ _ hp]

theorem ev_col (hh : h < m) (k : ℕ) : col.ev m k h = ((m^2-h:ℕ):ℂ) := by
  rw [col,ev_sub,ev_mul,ev_M,ev_H hh,Nat.cast_sub
    (hh.le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)),Nat.cast_pow,sq]

theorem ev_vol (hh : h < m) (k : ℕ) : vol.ev m k h = volume m h := by
  rw [vol,ev_mul,ev_M,ev_col hh,volume,Nat.cast_mul]

def ff (a : Circuit) (i : ℕ) : ℕ → Circuit
  | 0 => 1
  | n+1 => (a - num (i+n)) * ff a i n

theorem ff_join (m k h : ℕ) (a : Circuit) (i n : ℕ) :
    (ff a 0 i).ev m k h * (ff a i n).ev m k h = (ff a 0 (i+n)).ev m k h := by
  induction n with
  | zero => simp [ff]
  | succ n ih =>
    rw [ff,ev_mul,mul_left_comm,ih,← Nat.add_assoc,ff,ev_mul,Nat.zero_add]

theorem ev_ff {x : ℕ} (ha : a.ev m k h = x) (n : ℕ) :
    (ff a 0 n).ev m k h = x.descFactorial n := by
  induction n with
  | zero => simp [ff]
  | succ n ih =>
    rw [ff,ev_mul,ev_sub,ev_num,ha,ih,Nat.zero_add,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases hn : n ≤ x
    · rw [Nat.cast_sub hn]
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hn)]

def product (f : J → Circuit) : List J → Circuit
  | [] => 1
  | i :: l => f i * product f l

omit [DecidableEq J] in
theorem ev_product (m k h : ℕ) (f : J → Circuit) (l : List J) :
    (product f l).ev m k h = (l.map fun i ↦ (f i).ev m k h).prod := by
  induction l <;> simp_all [product]

def counts (f : J → ℕ → Circuit) (w : List J) :=
  product (fun i ↦ f i (w.count i)) w.dedup

theorem ev_counts (m k h : ℕ) (f : J → ℕ → Circuit) (w : List J) :
    (counts f w).ev m k h = ∏ i ∈ w.toFinset, (f i (w.count i)).ev m k h := by
  rw [counts,ev_product,← List.prod_toFinset _ w.nodup_dedup,List.toFinset_dedup]

def margin (f : J → Circuit) := counts fun i ↦ ff (f i) 0

theorem ev_margin {f : J → Circuit} {g : J → ℕ} (hf : ∀ i, (f i).ev m k h = g i)
    (w : List J) : (margin f w).ev m k h = falling g w := by
  simp only [margin,ev_counts,ev_ff (hf _),falling]

def base := ff M 0 6 * ff (M-1) 0 6 * ff vol 0 6

theorem ev_pred (hh : h < m) (k : ℕ) : (M-1).ev m k h = ((m-1:ℕ):ℂ) := by
  simp [Nat.cast_sub (show 1 ≤ m by omega)]

theorem ev_base (hh : h < m) (k : ℕ) : base.ev m k h = matchingBase m h := by
  simp only [base,ev_mul,ev_ff (ev_M m k h),ev_ff (ev_pred hh k),ev_ff (ev_vol hh k),
    matchingBase,Nat.cast_mul]

def complement (a b : Circuit) : ℕ → Circuit
  | 0 => 1
  | n+1 => base.power n * b * ff a (n+1) (6-(n+1))

theorem complement_eq (hab : (ff a 0 6 * b).ev m k h = base.ev m k h)
    {n : ℕ} (hn : n ≤ 6) :
    (complement a b n).ev m k h * (ff a 0 n).ev m k h = base.ev m k h ^ n := by
  cases n with
  | zero => simp [complement,ff]
  | succ n =>
    rw [complement,ev_mul,ev_mul,ev_power,mul_assoc,mul_comm ((ff a (n+1) _).ev m k h),
      ff_join,Nat.add_sub_of_le hn,mul_assoc,mul_comm (b.ev m k h),← ev_mul,hab,pow_succ]

abbrev W := List (Index 3 3)

def matchTerm (a b : Circuit) (r : Option (Fin 3) → Circuit) (c : Circuit) (w : W) :=
  margin r (w.map Prod.fst) * margin (fun _ ↦ c) (w.map Prod.snd) * complement a b w.length

theorem ev_match {x y : ℕ} {c : Circuit} {r : Option (Fin 3) → Circuit}
    {s : Option (Fin 3) → ℕ} (hh : h < m) (hx : 6 ≤ x)
    (hab : (ff a 0 6 * b).ev m k h = base.ev m k h) (ha : a.ev m k h = x)
    (hr : ∀ i, (r i).ev m k h = s i) (hc : c.ev m k h = y) (w : W) (hw : w.length ≤ 6) :
    (matchTerm a b r c w).ev m k h =
      (matchingBase m h : ℂ)^w.length * matching x s (fun _ ↦ y) w := by
  have hd := Nat.cast_ne_zero (R := ℂ) |>.mpr (Nat.descFactorial_pos.mpr (hw.trans hx)).ne'
  rw [matchTerm,ev_mul,ev_mul,ev_margin hr,ev_margin (fun _ ↦ hc),matching,
    ← mul_div_assoc,eq_div_iff hd,mul_assoc,← ev_ff ha,complement_eq hab hw,ev_base hh,
    mul_comm]

def row (x y : Circuit) : Option (Fin 3) → Circuit
  | none => x
  | some _ => y

def full := matchTerm M (ff (M-1) 0 6 * ff vol 0 6) (row (M-K) 1) 1
def partialTerm := matchTerm (M-1) (ff M 0 6 * ff vol 0 6) (row (M-1-K) 1) 1
def table := matchTerm vol (ff M 0 6 * ff (M-1) 0 6) (row (M*mean) (M*M)) col

theorem ev_full (hm : 12 ≤ m) (hh : h < m) (hk : k < m) (w : W) (hw : w.length ≤ 6) :
    (full w).ev m k h = (matchingBase m h : ℂ)^w.length * smallModel m k w := by
  apply ev_match hh (by omega) _ (ev_M m k h) _ (by simp) w hw
  · simp only [base,ev_mul,mul_assoc]
  · rintro (_|i) <;> simp [byRow,row,ev_K hh hk,Nat.cast_sub hk.le]

theorem ev_partial (hm : 12 ≤ m) (hh : h < m) (hk : k < m) (w : W) (hw : w.length ≤ 6) :
    (partialTerm w).ev m k h =
      (matchingBase m h : ℂ)^w.length * smallModel (m-1) k w := by
  apply ev_match hh (by omega) _ (ev_pred hh k) _ (by simp) w hw
  · simp only [base,ev_mul,mul_assoc,mul_left_comm]
  · rintro (_|i) <;> simp only [row,byRow,ev_sub (a := M-1),ev_pred hh,ev_K hh hk,
      Nat.cast_sub (by omega : k ≤ m-1),ev_one,Nat.cast_one]

theorem ev_table (hm : 12 ≤ m) (hh : h < m) (k : ℕ) (w : W) (hw : w.length ≤ 6) :
    (table w).ev m k h = (matchingBase m h : ℂ)^w.length * tableModel m k h w := by
  apply ev_match hh (by have := (volume_large hm hh).2; omega) _ (ev_vol hh k) _
    (ev_col hh k) w hw
  · rw [ev_mul,mul_comm,← ev_mul]; rfl
  · rintro (_|i) <;> simp [row,byRow,ev_mean hh,rowMean,sq]

end Circuit
end
end Sudoku.Rect
