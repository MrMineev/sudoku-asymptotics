module

public import Sudoku.RectanglePairMinor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mass, overlap and signed sum of columns with the common rectangle centre -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {s : Symbol m} {z : Array m k} {L : ℝ}

def ticket (u v : Fin m) : ℝ := 1 + if u = v then (m:ℝ) else 0

theorem ticket_ge (u v : Fin m) : 1 ≤ ticket u v := by
  unfold ticket; split <;> simp

def ink (f : Placement m h) (s : Symbol m) (z : Array m k)
    (i : Fin k) (u : Fin m) (r : Fin (Rect.size f s)) :=
  z (some i,(number f s r).val) *
    ((if (number f s r).val = u then 1 else 0) - common z i u)

theorem ink_sum {R : Type} [AddCommMonoid R] (f : Placement m h) (s : Symbol m)
    (u : Fin m) (g : Fin m → R) :
    (∑ r, if (number f s r).val = u then g (number f s r).val else 0) =
      if permits f s u then g u else 0 := by
  rw [Equiv.sum_comp (number f s) (fun t ↦ if t.val = u then g t.val else 0),
    ← sum_subtype (univ.filter (permits f s)) (by intro c; simp [permits])
      (fun t ↦ if t = u then g t else 0)]
  simp

theorem entry_eight (hc : Centred z L) (hl : L ≤ 7) (e : Index m k) : ‖z e‖ ≤ 8 := by
  have ht := norm_le_norm_sub_add (z e) 1
  rw [norm_one] at ht
  linarith [hc.near e]

theorem ink_bound (hc : Centred z L) (hl : L ≤ 7) (i : Fin k) (u : Fin m)
    (r : Fin (Rect.size f s)) :
    ‖ink f s z i u r‖ ≤ (if (number f s r).val = u then 8 else 0) + 64/(m:ℝ) := by
  rw [ink,mul_sub]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · split
    · rw [mul_one]; exact entry_eight hc hl _
    · simp
  rw [common,norm_mul,norm_div,Complex.norm_natCast,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul (entry_eight hc hl _) (entry_eight hc hl _) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)) (Nat.cast_nonneg _)

theorem ink_mass (hc : Centred z L) (hl : L ≤ 7) (i : Fin k) (u : Fin m) :
    ∑ r, ‖ink f s z i u r‖ ≤ 72 := by
  have hn : (Rect.size f s:ℝ) ≤ m := by
    exact_mod_cast (show Rect.size f s ≤ m by rw [Rect.size,allowed_card]; split <;> omega)
  have hm := Fin.pos u
  apply (sum_le_sum fun r _ ↦ ink_bound hc hl i u r).trans
  rw [sum_add_distrib,ink_sum f s u (fun _ ↦ (8:ℝ)),sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin]
  have ht := mul_le_mul_of_nonneg_right hn (show 0 ≤ 64/(m:ℝ) by positivity)
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at ht
  split <;> linarith

theorem ink_overlap (hc : Centred z L) (hl : L ≤ 7) (i j : Fin k) (u v : Fin m) :
    (m:ℝ) * (∑ r, ‖ink f s z i u r‖ * ‖ink f s z j v r‖) ≤ 10000 * ticket u v := by
  have hm := Fin.pos u
  have ht : ∑ r, (if (number f s r).val = u then (8:ℝ) else 0) * ‖ink f s z j v r‖ ≤
      8 * ((if u = v then 8 else 0) + 64/(m:ℝ)) := by
    apply (sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (ink_bound hc hl j v r)
      (by split <;> norm_num)).trans
    simp only [ite_mul,zero_mul]
    rw [ink_sum f s u (fun t ↦ 8 * ((if t = v then 8 else 0) + 64/(m:ℝ)))]
    split
    · exact le_rfl
    · split <;> positivity
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_right (ink_bound hc hl i u r) (norm_nonneg _)) (Nat.cast_nonneg _)).trans
  simp only [add_mul,sum_add_distrib,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (add_le_add ht
    (mul_le_mul_of_nonneg_left (ink_mass (f := f) (s := s) hc hl j v) (by positivity)))
    (Nat.cast_nonneg _)).trans
  unfold ticket
  split <;> field_simp <;> linarith

theorem ink_signed (hm : 2 ≤ m) (hc : Centred z L) (hL : 0 ≤ L) (hl : L ≤ 7)
    (b : Fin k ↪ Allowed f s) (i : Fin k) (u : Fin m) :
    (m:ℝ) * ‖∑ r, ink f s z i u r‖ ≤ 64 * penalty f s u := by
  let n := Rect.size f s
  let a := fun r ↦ z (some i,(number f s r).val)
  let x := z (some i,u)
  have hp : 0 < m := by omega
  by_cases h : permits f s u
  · let j := (number f s).symm (b i)
    have he : slot b (number f s j) = some i := (slot_some ..).mpr (by simp [j])
    have hd := (hc.view_mild hm hL b).residual.cols j
    simp only [permMatrix,Matrix.of_apply,Function.comp_apply,view,he,sum_sub_distrib,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hd
    have hs : ‖(m:ℂ) - ∑ r, a r‖ ≤ 8 := by
      have hn : ‖(m:ℂ) - n‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,abs_le]
        have hn : n ≤ m ∧ m ≤ n+1 := by unfold n Rect.size; rw [allowed_card]; split <;> omega
        constructor <;> linarith [show (n:ℝ) ≤ m by exact_mod_cast hn.1,
          show (m:ℝ) ≤ n+1 by exact_mod_cast hn.2]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (n:ℂ) _).trans
      rw [norm_sub_rev (n:ℂ)]
      exact (add_le_add hn (show ‖(∑ r, a r) - n‖ ≤ L from hd)).trans (by linarith)
    have hu : ∑ r, ink f s z i u r = x * ((m:ℂ) - ∑ r, a r) / m := by
      simp only [ink,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,← sum_mul]
      rw [ink_sum f s u (fun t ↦ z (some i,t)),ite_eq_left h,common]
      change x - (∑ r, a r) * (x / m) = _
      have h₀ : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      field_simp
    rw [hu,norm_div,norm_mul,Complex.norm_natCast,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),
      penalty,ite_eq_left h]
    exact (mul_le_mul (entry_eight hc hl _) hs (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have ht (r) : (number f s r).val ≠ u := fun e ↦ h (e ▸ (number f s r).property)
  have hu := (norm_sum_le univ _).trans (sum_le_sum fun r _ ↦ ink_bound (f := f) (s := s) hc hl i u r)
  simp only [ite_eq_right (ht _),zero_add,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hu
  apply (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
  rw [mul_left_comm,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),penalty,ite_eq_right h]
  have hn : (Rect.size f s:ℝ) ≤ m := by
    exact_mod_cast (show Rect.size f s ≤ m by rw [Rect.size,allowed_card]; split <;> omega)
  linarith

end
end
end Sudoku.Rect.Stack
