module

public import Sudoku.RectanglePins
public import Sudoku.RectanglePermanent

/-! # Marked partial-stack frequencies as products of available permanents -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Network SymbolAction Finset
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ} {f : Placement m h}

abbrev Labels (m k : ℕ) := Fin k → X m
abbrev Inserts (m k : ℕ) := Symbol m → Fin k → Fin m → ℂ

def response (p : Marks m k) (x y : Labels m k) : ℂ :=
  ∏ i, (component (p i) (y i) (x i) : ℂ) / (Network.copies (p i) (y i)).card

def readTests (c : Centre m k) (p : Marks m k) (a : Input m k) (y : Labels m k) :=
  ∏ i, test (c i) (p i) (a i) (y i)

theorem observe_eq (c : Centre m k) (a : Input m k) (p : Marks m k) (x : Labels m k) :
    observe c a p x = ∑ y, readTests c p a y * response p x y := by
  simp only [observe,sample,readTests,response,← prod_mul_distrib,Fintype.prod_sum,
    div_mul_eq_mul_div,← mul_div_assoc]

def modify (z : Array m k) (L : Fin k → Fin m → ℂ) : Array m k
  | (none,j) => z (none,j)
  | (some i,j) => z (some i,j) * L i j

theorem modify_entry {s : Symbol m} (a : Fin k ↪ Allowed f s)
    (z : Array m k) (L : Fin k → Fin m → ℂ) :
    monomial (modify z L) (entry a) =
      monomial z (entry a) * ∏ i, L i (a i).val := by
  have he (x : ℂ) (P : Prop) [Decidable P] :
      x ^ (if P then 1 else 0 : ℕ) = if P then x else 1 := by split <;> simp
  simp only [monomial,Fintype.prod_prod_type,Fintype.prod_option,modify,entry,
    he,prod_ite_eq,mem_univ,ite_true,prod_mul_distrib,mul_assoc]

def evaluate (L : Inserts m k) (a : Input m k) := ∏ s, ∏ i, L s i (a i s)

theorem marked_product (f : Placement m h) (z : Array m k) (L : Inserts m k) :
    (∑ a : Draw f k, monomial z (Rect.profile a) * evaluate L (raw a)) =
      (Fintype.card (Draw f k) : ℂ) * ∏ s, factor f s (modify z (L s)) := by
  have he (a : Draw f k) :
      monomial z (Rect.profile a) = ∏ s, monomial z (entry (a s)) := by
    simp only [monomial,profile_sum]
    rw [prod_comm (s := (univ : Finset (Symbol m)))]
    simp only [prod_pow_eq_pow_sum]
  conv_lhs =>
    simp only [he,evaluate,raw,← prod_mul_distrib,← modify_entry]
  rw [← Fintype.prod_sum (fun s (a : Fin k ↪ Allowed f s) ↦
    monomial (modify z (L s)) (entry a))]
  unfold Draw
  rw [Fintype.card_pi,Nat.cast_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro s _
  by_cases hn : Nonempty (Fin k ↪ Allowed f s)
  · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).symm
  have : IsEmpty (Fin k ↪ Allowed f s) := not_nonempty_iff.mp hn
  simp

def insertions (b : Fin k → Bool) (u : Labels m k) (c : Centre m k)
    (p : Marks m k) (y : Labels m k) : Inserts m k := fun s i j ↦
  (if b i then if (u i).val s = j then 1 else 0 else 1) *
  (if s ∈ p i then (if j = (y i).val s then 1 else 0) - c i ((y i).val s) else 1)

theorem insertion_test (b : Fin k → Bool) (u : Labels m k) (c : Centre m k)
    (p : Marks m k) (y : Labels m k) (a : Input m k) :
    (pinWeight b u a : ℂ) * readTests c p a y =
    (Fintype.card (X m):ℂ) ^ (pinned b).card * evaluate (insertions b u c p y) a := by
  have ht (i : Fin k) :
      (∏ s, if b i then if (u i).val s = a i s then (1:ℂ) else 0 else 1) =
        if b i then if (u i).val = a i then 1 else 0 else 1 := by
    cases hb : b i <;> simp [prod_ite_zero,funext_iff]
  simp only [evaluate,insertions,prod_mul_distrib]
  rw [prod_comm,prod_comm (f := fun s i ↦ if s ∈ p i then
    (if a i s = (y i).val s then (1:ℂ) else 0) - c i ((y i).val s) else 1)]
  simp only [ht,prod_ite_mem,univ_inter,readTests,test]
  rw [← mul_assoc]
  congr 1
  rw [← prod_const (s := pinned b),pinWeight,Complex.ofReal_prod,pinned,prod_filter,
    prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases hb : b i <;> simp [mul_ite,apply_ite Complex.ofReal]

def markedFactors (f : Placement m h) (z : Array m k) (L : Inserts m k) :=
  ∏ s, factor f s (modify z (L s))

theorem marked_permanent (a : Draw f k) (z : Array m k) (L : Inserts m k) :
    markedFactors f z L =
      ∏ s, (expanded (a s) (modify z (L s))).permanent / (Fintype.card (Allowed f s)).factorial :=
  prod_congr rfl fun s _ ↦ factor_eq (a s) _

theorem pin_phase (f : Placement m h) (b : Fin k → Bool) (u : Labels m k)
    (z : Array m k) (c : Centre m k) (p : Marks m k) (x : Labels m k) :
    atPhase f (pinWeight b u) z c p x =
    (Fintype.card (Draw f k) : ℂ) * (Fintype.card (X m):ℂ) ^ (pinned b).card /
      monomial z (target m k h) *
      ∑ y, markedFactors f z (insertions b u c p y) * response p x y := by
  simp only [atPhase,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,observe_eq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have he (a : Draw f k) :
      monomial z (Rect.profile a) / monomial z (target m k h) * (pinWeight b u (raw a) : ℂ) *
          (readTests c p (raw a) y * response p x y) =
        monomial z (Rect.profile a) * evaluate (insertions b u c p y) (raw a) *
          ((Fintype.card (X m):ℂ) ^ (pinned b).card / monomial z (target m k h) * response p x y) := by
    rw [mul_assoc,← mul_assoc (↑(pinWeight b u (raw a)) : ℂ),insertion_test]
    ring
  simp_rw [he]
  rw [← sum_mul,marked_product,markedFactors]
  ring

theorem unpinned_phase (f : Placement m h) (z : Array m k) (c : Centre m k)
    (p : Marks m k) (x : Labels m k) :
    atPhase f 1 z c p x =
    (Fintype.card (Draw f k) : ℂ) / monomial z (target m k h) *
      ∑ y, markedFactors f z (insertions (fun _ ↦ false) x c p y) * response p x y := by
  have he : pinned (fun _ : Fin k ↦ false) = ∅ := by ext; simp [pinned]
  have ht : pinWeight (fun _ ↦ false) x = 1 := by funext a; simp [pinWeight,he]
  simpa only [ht,he,card_empty,pow_zero,mul_one] using
    pin_phase f (fun _ ↦ false) x z c p x

end
end
end Sudoku.Rect.Stack
