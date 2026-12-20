module

public import Sudoku.RectanglePairColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two marks at the same symbol, including a forbidden requested letter -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Mesh
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {s : Symbol m} {z : Array m k} {L : ℝ}

def markedView (b : Fin k ↪ Allowed f s) (z : Array m k) (c : Centre m k)
    (p : Marks m k) (y : Labels m k) :=
  permMatrix (modify z (insertions (fun _ ↦ false) y c p y s) ∘ view b)

def indexOf (b : Fin k ↪ Allowed f s) (i : Fin k) := (number f s).symm (b i)

theorem view_ink (b : Fin k ↪ Allowed f s) (z : Array m k) (p : Marks m k)
    (y : Labels m k) (i : Fin k) (hi : s ∈ p i) (r : Fin (Rect.size f s)) :
    markedView b z (common z) p y r (indexOf b i) = ink f s z i ((y i).val s) r := by
  have he : slot b (number f s (indexOf b i)) = some i :=
    (slot_some ..).mpr (by simp [indexOf])
  simp [markedView,permMatrix,view,he,modify,insertions,hi,ink]

theorem view_plain (b : Fin k ↪ Allowed f s) (z : Array m k) (c : Centre m k)
    (p : Marks m k) (y : Labels m k) (r t : Fin (Rect.size f s))
    (ht : ∀ i, s ∈ p i → t ≠ indexOf b i) :
    permMatrix (z ∘ view b) r t = markedView b z c p y r t := by
  simp only [markedView,permMatrix,Matrix.of_apply,Function.comp_apply,view]
  cases he : slot b (number f s t) with
  | none => rfl
  | some i =>
    have hn : s ∉ p i := fun hi ↦ ht i hi
      ((number f s).symm_apply_eq.mpr ((slot_some ..).mp he)).symm
    simp [modify,insertions,hn]

theorem ordered_pair (hm : 2 ≤ m) (hc : Centred z L) (hL : 0 ≤ L) (hl : L ≤ 7)
    (b : Fin k ↪ Allowed f s) (p : Marks m k) (y : Labels m k)
    (i j : Fin k) (hij : i ≠ j) (hp : ∀ l, s ∈ p l ↔ l = i ∨ l = j)
    (hv : penalty f s ((y j).val s) ≤ ticket ((y i).val s) ((y j).val s)) :
    ‖markRatio f z (common z) p y s‖ ≤
      10^14 * ticket ((y i).val s) ((y j).val s) / (m:ℝ)^3 := by
  have hi := (hp i).mpr (Or.inl rfl)
  have hj := (hp j).mpr (Or.inr rfl)
  have ht : indexOf b i ≠ indexOf b j := fun e ↦
    hij (b.injective ((number f s).symm.injective e))
  have hn := size_lower hm f s
  have hu : (m:ℝ) ≤ 2 * Rect.size f s := by exact_mod_cast hn
  have : 0 < Rect.size f s := by omega
  have hw : 0 < (Rect.size f s:ℝ)/128 := by positivity
  rw [markRatio,factor_view b,factor_view b,div_div_div_cancel_right₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  apply pair_ratio (B := markedView b z (common z) p y) (hc.view_mild hm hL b)
    hw (by ring) hl ht _ (by positivity) (by linarith) (ticket_ge ..)
  · simp only [columnMass,view_ink b z p y i hi]
    exact ink_mass hc hl _ _
  · simp only [columnMass,view_ink b z p y j hj]
    exact ink_mass hc hl _ _
  · simp only [view_ink b z p y j hj]
    exact (ink_signed hm hc hL hl b _ _).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  · simp only [view_ink b z p y i hi,view_ink b z p y j hj]
    exact ink_overlap hc hl _ _ _ _
  intro r t hi' hj'
  apply view_plain
  intro l h
  rcases (hp l).mp h with rfl | rfl
  · exact hi'
  exact hj'

theorem ticket_symm (u v : Fin m) : ticket u v = ticket v u := by simp [ticket,eq_comm]

theorem ticket_choice (f : Placement m h) (s : Symbol m) (u v : Fin m) :
    penalty f s v ≤ ticket u v ∨ penalty f s u ≤ ticket v u := by
  by_cases hv : permits f s v
  · left; rw [penalty,ite_eq_left hv]; exact ticket_ge ..
  by_cases hu : permits f s u
  · right; rw [penalty,ite_eq_left hu]; exact ticket_ge ..
  have he : u = v := by
    unfold permits at hu hv
    push Not at hu hv
    obtain ⟨p,hp,rfl⟩ := hu
    obtain ⟨q,hq,rfl⟩ := hv
    exact congrArg Prod.snd (f.injective (hp.trans hq.symm))
  left
  simp [ticket,penalty,hv,he]

def PairBound (f : Placement m h) (z : Array m k) (c : Centre m k) :=
  ∀ (σ : BoxOrder m h) (p : Marks m k) (y : Labels m k) (s : Symbol m)
    (i j : Fin k), i ≠ j → (∀ l, s ∈ p l ↔ l = i ∨ l = j) →
    ‖markRatio (permuted f σ) z c p y s‖ ≤
      10^14 * ticket ((y i).val s) ((y j).val s) / (m:ℝ)^3

theorem centred_pair (hm : 2 ≤ m) (hk : k < m) (hc : Centred z L) (hL : 0 ≤ L)
    (hl : L ≤ 7) (f : Placement m h) : PairBound f z (common z) := by
  intro σ p y s i j hij hp
  obtain ⟨a,_⟩ := generating_permanents hk (permuted f σ) z
  rcases ticket_choice (permuted f σ) s ((y i).val s) ((y j).val s) with h | h
  · exact ordered_pair hm hc hL hl (a s) p y i j hij hp h
  rw [ticket_symm]
  exact ordered_pair hm hc hL hl (a s) p y j i hij.symm
    (fun l ↦ (hp l).trans or_comm) h

theorem disc_pair (hm : 2 ≤ m) (hg : 10^16 ≤ growth m) (hk : k < m)
    (hz : Disc (64*radius m) (cutoff m) z) (f : Placement m h) :
    ∃ c, SingleBound f z c 120000000 ∧ PairBound f z c := by
  obtain ⟨a,ha,L,hL,hl,hc⟩ := scaled_disc hg hk hz
  refine ⟨common (gauge a z),?_,?_⟩
  · intro σ p y s i hi
    obtain ⟨b,_⟩ := generating_permanents hk (permuted f σ) z
    rw [← mark_gauge (b s) a ha]
    exact centred_single hm hk hL hl hc f σ p y s i hi
  intro σ p y s i j hij hp
  obtain ⟨b,_⟩ := generating_permanents hk (permuted f σ) z
  rw [← mark_gauge (b s) a ha]
  exact centred_pair hm hk hc hL hl f σ p y s i j hij hp

end
end
end Sudoku.Rect.Stack
