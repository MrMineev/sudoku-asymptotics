module

public import Sudoku.RectangleReduction
public import Sudoku.Fourier
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp

/-! # Fourier inversion with a partial band

The compressed row `none` records the unused letters at each symbol.
Every injection uses a given letter at most once, and the exclusions remove
exactly `h` copies of each letter. Thus balance of the recorded rows forces
the dummy counts, even when some columns of the individual injections are absent.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {f : Placement m h} {ζ : ℂ}

abbrev Index (m k : ℕ) := Option (Fin k) × Fin m
abbrev Array (m k : ℕ) := Index m k → ℂ

def target (m k h : ℕ) (e : Index m k) :=
  match e.1 with
  | none => m*(m-k)-h
  | some _ => m

def used (a : Draw f k) (i : Fin k) (c : Fin m) :=
  Fintype.card (Fibre (fun s ↦ (a s i).val) c)

def profile (a : Draw f k) (e : Index m k) :=
  match e.1 with
  | none => m^2-h-∑ i, used a i e.2
  | some i => used a i e.2

theorem profile_iff (a : Draw f k) :
    (∀ e, profile a e = target m k h e) ↔ BalancedDraw a := by
  refine ⟨fun ha i c ↦ ha (some i,c), ?_⟩
  rintro ha ⟨_|i,c⟩
  · have he (i) : used a i c = m := ha i c
    simp only [profile, target, he, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [sq,Nat.mul_sub,Nat.sub_right_comm,mul_comm k m]
  · exact ha i c

def phase (ζ : ℂ) (w : Index m k → Fin q) : Array m k := fun e ↦ ζ ^ (w e).val
def monomial (z : Array m k) (d : Index m k → ℕ) := ∏ e, z e ^ d e
def mass (ζ : ℂ) (q : ℕ) (F : Array m k → ℂ) :=
  (∑ w : Index m k → Fin q, F (phase ζ w)) / (q : ℂ) ^ Fintype.card (Index m k)

theorem project (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) (a : Draw f k) :
    (∑ w : Index m k → Fin q, monomial (phase ζ w) (profile a) /
      monomial (phase ζ w) (target m k h)) =
    if BalancedDraw a then (q : ℂ)^Fintype.card (Index m k) else 0 := by
  have ht (e : Index m k) : target m k h e < q := by
    rcases e with ⟨_|i,c⟩
    · exact lt_of_le_of_lt ((Nat.sub_le _ _).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le m k)).trans (sq m).symm.le)) hq
    · exact (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans_lt hq
  have hp (e) : profile a e < q := by
    rcases e with ⟨_|i,c⟩
    · exact lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hq
    · exact lt_of_le_of_lt ((Fintype.card_subtype_le
        (fun s ↦ (a s i).val = c)).trans (Fintype.card_fin _).le) hq
  unfold monomial phase
  simp_rw [← prod_div_distrib]
  rw [← Fintype.prod_sum (fun e (w : Fin q) ↦
    (ζ ^ w.val) ^ profile a e / (ζ ^ w.val) ^ target m k h e)]
  simp_rw [fun e ↦ root_filter hz (hp e) (ht e)]
  simp only [prod_ite_zero, mem_univ, forall_const, profile_iff, prod_const, card_univ]

def generating (f : Placement m h) (z : Array m k) :=
  (∑ a : Draw f k, monomial z (profile a)) / (Fintype.card (Draw f k) : ℂ)

def integrand (f : Placement m h) (z : Array m k) :=
  generating f z / monomial z (target m k h)

theorem inversion (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) (hh : h ≤ m)
    (f : Placement m h) :
    mass (m := m) (k := k) ζ q (integrand f) = (prob m k h : ℂ) := by
  have he (g : Placement m h) :
      Fintype.card {a : Draw g k // BalancedDraw a} = U m k h :=
    (Fintype.card_congr (stackEquiv g k)).trans (stacks_eq hh g g.injective)
  have hw (z : Array m k) : integrand f z =
      (∑ a : Draw f k, monomial z (profile a) / monomial z (target m k h)) /
        Fintype.card (Draw f k) := by
    rw [integrand, generating, div_right_comm]
    simp only [div_eq_mul_inv, sum_mul]
  have hd {α : Type} [Fintype α] (g : α → ℂ) (b : ℂ) :
      (∑ i, g i / b) = (∑ i, g i) / b := by simp only [div_eq_mul_inv, sum_mul]
  unfold mass
  simp_rw [hw]
  rw [hd]
  rw [sum_comm]
  simp_rw [project hz hq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype, he,
    draw_card, prob, dite_eq_left hh]
  simp only [he, draw_card, Complex.ofReal_div, Complex.ofReal_natCast]
  have hn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_le _ |>.trans_lt hq).ne'
  rw [div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

end
end
end Sudoku.Rect
