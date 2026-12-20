module

public import Sudoku.RectangleNumerator
import Mathlib.Tactic.Ring

/-! # Sharing repeated subwords during kernel reduction -/

namespace Sudoku.Rect.Circuit
@[expose] public section

def label (i : Fin 3) (f : Fin 3 → Circuit) :=
  if i = 0 then f 0 else if i = 1 then f 1 else f 2

def letter (x : Index 3 3) (f : Index 3 3 → Circuit) :=
  label x.2 fun j ↦ match x.1 with
  | none => f (none,j)
  | some i => label i fun r ↦ f (some r,j)

def share : W → (W → Circuit) → Circuit
  | [], f => f []
  | x :: xs, f => share xs fun w ↦ letter x fun e ↦ f (e :: w)

theorem label_eq (i : Fin 3) (f : Fin 3 → Circuit) : label i f = f i := by
  unfold label
  split_ifs <;> congr 1 <;> omega

theorem share_eq (w : W) (f : W → Circuit) : share w f = f w := by
  induction w generalizing f with
  | nil => rfl
  | cons x w ih =>
    rw [share,ih,letter,label_eq]
    rcases x with ⟨_|i,j⟩ <;> simp [label_eq]

def shortLog (A : W → Circuit) : ℕ → W → Circuit
  | 0, _ => 0
  | _+1, [] => 0
  | r+1, e :: w => A (e :: w) - split w (fun u v ↦
      if u.isEmpty then 0 else share u A * share (e :: v) (shortLog A r))

theorem shortLog_eq (A : W → Circuit) (n : ℕ) : shortLog A n = logTerm A n := by
  induction n with
  | zero => funext w; rfl
  | succ n ih =>
    funext w
    cases w <;> simp [shortLog,logTerm,share_eq,ih]

def delta (w : W) :=
  (M*M-M*H) * shortLog full w.length w +
    H*(M-num (w.map Prod.snd).toFinset.card) * shortLog partialTerm w.length w -
    shortLog table w.length w

theorem delta_eq : delta = difference := by
  funext w
  simp only [delta,difference,shortLog_eq]

theorem poly_add (x y : Circuit) : (x+y).poly = x.poly + y.poly := rfl
theorem poly_sub (x y : Circuit) : (x-y).poly = x.poly - y.poly := rfl
theorem poly_mul (x y : Circuit) : (x*y).poly = x.poly * y.poly := rfl
theorem poly_zero : (0 : Circuit).poly = 0 := Nat.cast_zero
theorem poly_one : (1 : Circuit).poly = 1 := Nat.cast_one
theorem poly_num (n : ℕ) : (num n).poly = n := rfl

theorem ff_head (a : Circuit) :
    (ff a 0 6).poly = a.poly * (ff a 1 5).poly := by
  simp only [ff,poly_mul,poly_sub,poly_num,Nat.reduceAdd,Nat.cast_zero]
  ring

theorem single_match (a b : Circuit) (r : Option (Fin 3) → Circuit) (c : Circuit)
    (e : Index 3 3) :
    (matchTerm a b r c [e]).poly =
      (r e.1).poly * c.poly * (b.poly * (ff a 1 5).poly) := by
  have h (x : Circuit) : (ff x 0 1).poly = x.poly := by
    simp [ff,poly_mul,poly_sub,poly_num,poly_one]
  simp [matchTerm,margin,counts,product,complement,power,poly_mul,h,poly_one]

set_option maxHeartbeats 2000000 in
theorem single_zero (e : Index 3 3) : (difference [e]).poly = 0 := by
  have hc : ([e].map Prod.snd).toFinset.card = 1 := by simp
  simp only [difference,List.length_singleton,logTerm,split,List.isEmpty_nil,↓reduceIte,
    hc,
    full,partialTerm,table,poly_add,poly_mul,poly_sub,poly_zero,single_match,ff_head]
  rcases e with ⟨_|i,j⟩ <;>
    simp only [row,vol,col,H,mean,K,poly_mul,poly_sub,poly_num,poly_one,Nat.cast_one] <;> ring

theorem split_congr (w : W) {F G : W → W → Circuit}
    (he : ∀ u v, (F u v).poly = (G u v).poly) :
    (split w F).poly = (split w G).poly := by
  induction w generalizing F G with
  | nil => exact he [] []
  | cons e w ih =>
    rw [split,split,poly_add,poly_add]
    congr 1 <;> apply ih <;> exact fun _ _ ↦ he _ _

def shortExp : ℕ → W → Circuit
  | _, [] => 1
  | 0, _ :: _ => 0
  | r+1, e :: w => split w (fun u v ↦
      if v.isEmpty then 0 else share u (shortExp r) * share (e :: v) delta)

theorem shortExp_eq (n : ℕ) (w : W) : (shortExp n w).poly = (exponential n w).poly := by
  induction n generalizing w with
  | zero => cases w <;> rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons e w =>
      rw [shortExp,exponential]
      apply split_congr
      intro u v
      cases v <;> simp [share_eq,poly_mul,poly_zero,single_zero,ih,delta_eq]

open Mesh
noncomputable section

def compact (n b : ℕ) :=
  total (fun z ↦ num (Formula.orders z) * total (fun p ↦
    weight p * share (List.ofFn (p ∘ z)).reverse (fun w ↦ moments w * shortExp n w))
    (reps b)) (Formula.shapeList b n)

def bundle (n : ℕ) := num 6 * compact n 1 + num 3 * compact n 2 + compact n 3

theorem total_congr {I : Type} {f g : I → Circuit} (l : List I)
    (he : ∀ i, (f i).poly = (g i).poly) : (total f l).poly = (total g l).poly := by
  induction l <;> simp_all [total,poly_add]

theorem compact_eq (n b : ℕ) : (compact n b).poly = (shape n b).poly := by
  unfold compact shape
  apply total_congr
  intro z
  rw [poly_mul,poly_mul]
  congr 1
  apply total_congr
  intro p
  simp only [term,poly_mul,share_eq,shortExp_eq,List.length_reverse,List.length_ofFn]

theorem bundle_eq (n : ℕ) : (bundle n).poly = (jet n).poly := by
  simp only [bundle,jet,poly_add,poly_mul,compact_eq]

def packed :=
  num 2160 * scale.power 4 * bundle 2 + num 720 * scale.power 3 * bundle 3 +
    num 180 * scale.power 2 * bundle 4 + num 36 * scale * bundle 5 + num 6 * bundle 6 -
    num 90 * scale.power 2 * (bundle 2).power 2 - num 60 * scale * bundle 2 * bundle 3 -
    num 15 * bundle 2 * bundle 4 - num 10 * (bundle 3).power 2 + num 5 * (bundle 2).power 3 -
    num 2160 * base.power 6 * mean.power 4 * target

theorem packed_eq : packed.poly = residual.poly := by
  simp only [packed,residual,cumulant,power,poly_add,poly_sub,poly_mul,bundle_eq]

end
end
end Sudoku.Rect.Circuit
