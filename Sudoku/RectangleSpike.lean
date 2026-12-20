module

public import Sudoku.RectangleLeafGram
import Mathlib.Tactic.Ring

/-! # A single insertion is the response to one cell, less the common centre -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Matrix
open scoped Classical
noncomputable section
variable {m k h n : ℕ} {f : Placement m h} {s : Symbol m}

theorem mark_gauge (b : Fin k ↪ Allowed f s) (a : Line m k → ℂ) (ha : ∀ l, a l ≠ 0)
    (z : Array m k) (c : Centre m k) (p : Marks m k) (y : Labels m k) :
    markRatio f (gauge a z) c p y s = markRatio f z c p y s := by
  let L := insertions (fun _ ↦ false) y c p y s
  have he : modify (gauge a z) L = gauge a (modify z L) := by
    funext e
    rcases e with ⟨_|i,j⟩ <;> simp [modify,gauge_apply]
    ring
  let u (i) := a (.inl (slot b (number f s i)))
  let v (j) := a (.inr (number f s j).val)
  have hu : (∏ i, u i) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ ha _
  have hv : (∏ j, v j) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ ha _
  have hg (w : Array m k) : gauge a w ∘ view b = rescale (w ∘ view b) u v := by
    funext e
    exact gauge_apply _ _ _
  unfold markRatio
  rw [he]
  have hn : ((Rect.size f s).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [factor_view b,hg,permanent_rescale,div_div_div_cancel_right₀ hn,mul_div_mul_right _ _ hv,
    mul_div_mul_right _ _ hu]
  rfl

theorem column_response (A B V : Square ℂ n) (j : Fin n) (q : ℂ)
    (hn : A.permanent ≠ 0)
    (hv : ∀ r t, t ≠ j → V r t = 0)
    (hb : ∀ r t, t ≠ j → B r t = A r t)
    (hj : ∀ r, B r j = V r j - q * A r j) :
    B.permanent / A.permanent = Sudoku.response A V - q := by
  rw [Sudoku.response,sum_eq_single_of_mem j (mem_univ _)]
  · rw [div_sub' hn,div_left_inj₀ hn,mul_comm _ q]
    unfold Matrix.permanent
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro σ _
    have h₁ : ∏ t ∈ univ.erase j, B (σ t) t = ∏ t ∈ univ.erase j, A (σ t) t :=
      prod_congr rfl fun t ht ↦ hb _ _ (ne_of_mem_erase ht)
    have h₂ : ∏ t ∈ univ.erase j, (A.updateCol j (fun r ↦ V r j)) (σ t) t =
        ∏ t ∈ univ.erase j, A (σ t) t :=
      prod_congr rfl fun _ ht ↦ updateCol_ne (ne_of_mem_erase ht)
    rw [← mul_prod_erase _ _ (mem_univ j),hj,h₁,
      ← mul_prod_erase _ (fun t ↦ (A.updateCol j (fun r ↦ V r j)) (σ t) t) (mem_univ j),
      updateCol_self,h₂,← mul_prod_erase _ (fun t ↦ A (σ t) t) (mem_univ j)]
    ring
  intro t _ ht
  apply sum_eq_zero
  intro σ _
  exact prod_eq_zero (mem_univ t) (by rw [updateCol_self,hv _ _ ht])

def impulse (e : Index m k) (x : ℂ) : Array m k := fun d ↦ if d = e then x else 0

theorem single_response (b : Fin k ↪ Allowed f s) (z : Array m k) (c : Centre m k)
    (p : Marks m k) (y : Labels m k) (i : Fin k) (hi : ∀ l, s ∈ p l ↔ l = i)
    (hn : factor f s z ≠ 0) :
    markRatio f z c p y s =
      Sudoku.response (permMatrix (z ∘ view b))
        (permMatrix (impulse (some i,(y i).val s) (z (some i,(y i).val s)) ∘ view b)) -
        c i ((y i).val s) := by
  rw [markRatio,factor_view b,factor_view b,div_div_div_cancel_right₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rw [factor_view b] at hn
  let j := (number f s).symm (b i)
  have ht (t) : slot b (number f s t) = some i ↔ t = j := by
    rw [slot_some,← (number f s).symm_apply_eq,eq_comm]
  apply column_response _ _ _ j _ (div_ne_zero_iff.mp hn).1
  · intro r t h
    simp [permMatrix,impulse,view,ht,h]
  · intro r t h
    have hu := mt (ht t).mp h
    simp only [permMatrix,of_apply,Function.comp_apply,view]
    cases he : slot b (number f s t) with
    | none => rfl
    | some l =>
      have hl : l ≠ i := by simpa [he] using hu
      simp [modify,insertions,hi,hl]
  intro r
  have hj := (ht j).mpr rfl
  by_cases he : (number f s r).val = (y i).val s <;>
    simp [permMatrix,impulse,view,hj,modify,insertions,hi,he] <;> ring

theorem impulse_sum {R : Type} [AddCommMonoid R] (b : Fin k ↪ Allowed f s)
    (i : Fin k) (j : Fin m) (x : R) :
    (∑ e, if view b e = (some i,j) then x else 0) = if permits f s j then x else 0 := by
  simp only [Fintype.sum_prod_type,view,Prod.mk.injEq,slot_some,ite_and]
  rw [Equiv.sum_comp (number f s)
    (fun r ↦ ∑ t, if b i = r then if (number f s t).val = j then x else 0 else 0)]
  rw [sum_eq_single_of_mem (b i) (mem_univ _)]
  · simp only [ite_true]
    rw [Equiv.sum_comp (number f s) (fun t ↦ if t.val = j then x else 0),
      ← sum_subtype (univ.filter (permits f s)) (by intro c; simp [permits])
        (fun t ↦ if t = j then x else 0)]
    simp
  intro t _ ht
  simp [Ne.symm ht]

end
end
end Sudoku.Rect.Stack
