module

public import Sudoku.RectangleLast
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp

/-! # Independent injections before conditioning on balance -/

namespace Sudoku.Rect
@[expose] public section
open Function Finset
open scoped Classical
noncomputable section
variable {m k h : ℕ}

abbrev Allowed (f : Placement m h) (s : Symbol m) :=
  {c : Fin m // ∀ p, f p = s → c ≠ p.2}

abbrev Draw (f : Placement m h) (k : ℕ) := (s : Symbol m) → (Fin k ↪ Allowed f s)

def BalancedDraw {f : Placement m h} (a : Draw f k) :=
  ∀ i, Balanced fun s ↦ (a s i).val

def stackEquiv (f : Placement m h) (k : ℕ) :
    {a : Draw f k // BalancedDraw a} ≃ {y : Fin k → X m // Admissible f y} where
  toFun a := ⟨fun i ↦ ⟨fun s ↦ (a.val s i).val, a.property i⟩,
    fun s _ _ he ↦ (a.val s).injective (Subtype.ext he),
    fun i p ↦ (a.val (f p) i).property p rfl⟩
  invFun y := ⟨fun s ↦ ⟨fun i ↦ ⟨(y.val i).val s, fun p he ↦ by
    rw [← he]; exact y.property.2 i p⟩,
    fun _ _ he ↦ y.property.1 s (congrArg Subtype.val he)⟩, fun i ↦ (y.val i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem allowed_card (f : Placement m h) (s : Symbol m) :
    Fintype.card (Allowed f s) = if s ∈ Set.range f then m-1 else m := by
  split
  · rename_i hs
    obtain ⟨p,rfl⟩ := hs
    let e : Allowed f (f p) ≃ {c : Fin m // ¬ c = p.2} :=
      (Equiv.refl _).subtypeEquiv fun c ↦ ⟨fun hc ↦ hc p rfl, fun hc q he ↦ by
        obtain rfl := f.injective he; exact hc⟩
    rw [Fintype.card_congr e, Fintype.card_subtype_compl (fun c ↦ c = p.2)]
    simp
  · rename_i hs
    let e : Allowed f s ≃ Fin m := Equiv.subtypeUnivEquiv fun _ p hp ↦
      (hs ⟨p,hp⟩).elim
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)

def multiplicity (m k h : ℕ) :=
  m.descFactorial k ^ (m^2-m*h) * (m-1).descFactorial k ^ (m*h)

theorem draw_card (f : Placement m h) (k : ℕ) :
    Fintype.card (Draw f k) = multiplicity m k h := by
  let S := univ.filter fun s ↦ s ∈ Set.range f
  have hs : S.card = m*h := by
    rw [show S = univ.image f from by ext s; simp [S,Set.mem_range],
      card_image_of_injective _ f.injective]
    simp [Nat.mul_comm]
  unfold Draw
  rw [Fintype.card_pi, ← prod_mul_prod_compl S]
  have hin (s) (hs : s ∈ S) : Fintype.card (Fin k ↪ Allowed f s) =
      (m-1).descFactorial k := by
    rw [Fintype.card_embedding_eq, allowed_card, ite_eq_left (mem_filter.mp hs).2, Fintype.card_fin]
  have hout (s) (hs : s ∈ Sᶜ) : Fintype.card (Fin k ↪ Allowed f s) =
      m.descFactorial k := by
    have hn : s ∉ Set.range f := by simpa [S] using hs
    rw [Fintype.card_embedding_eq, allowed_card, ite_eq_right hn, Fintype.card_fin]
  rw [prod_congr rfl hin, prod_congr rfl hout, prod_const, prod_const, card_compl, hs,
    mul_comm]
  simp [Symbol,multiplicity]

def prob (m k h : ℕ) : ℝ :=
  if hh : h ≤ m then
    let f : Placement m h := ⟨forbidden hh, forbidden_inj hh⟩
    (Fintype.card {a : Draw f k // BalancedDraw a} : ℝ) / Fintype.card (Draw f k)
  else 0

theorem U_prob (hh : h ≤ m) (hk : k < m) :
    (U m k h : ℝ) = (multiplicity m k h : ℝ) * prob m k h := by
  let f : Placement m h := ⟨forbidden hh, forbidden_inj hh⟩
  have he : Fintype.card {a : Draw f k // BalancedDraw a} = U m k h :=
    (Fintype.card_congr (stackEquiv f k)).trans (stacks_eq hh f f.injective)
  have hp : 0 < multiplicity m k h := mul_pos
    (pow_pos (Nat.descFactorial_pos.mpr hk.le) _)
    (pow_pos (Nat.descFactorial_pos.mpr (by omega)) _)
  rw [prob, dite_eq_left hh]
  change _ = _ * ((Fintype.card {a : Draw f k // BalancedDraw a} : ℝ) / Fintype.card (Draw f k))
  rw [he, draw_card, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]

end
end
end Sudoku.Rect
