module

public import Sudoku.ScaledMatching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Polynomial expressions for scaled mixed log derivatives -/

namespace Sudoku.Mesh.Formula
@[expose] public section
variable {m : ℕ}
abbrev W := List (Cell 3)

def split : W → (W → W → Formula) → Formula
  | [], F => F [] []
  | e :: w, F => split w (fun u v ↦ F (e :: u) v) + split w (fun u v ↦ F u (e :: v))

theorem atX_split (w : W) {x c : ℂ} {F : W → W → Formula} {G : W → W → ℂ}
    (h : ∀ u v, u.length + v.length = w.length → (F u v).atX x = c * G u v) :
    (split w F).atX x = c * splitWords w G := by
  induction w generalizing F G with
  | nil => exact h [] [] rfl
  | cons e w ih =>
    rw [split,atX_add,splitWords,mul_add]
    congr 1
    · apply ih
      intro u v huv
      exact h _ _ (by simp only [List.length_cons]; omega)
    · apply ih
      intro u v huv
      exact h _ _ (by simp only [List.length_cons]; omega)

def logarithm (s : ℕ) : ℕ → W → Formula
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, e :: w => matching s (e :: w) - split w (fun u v ↦
      if u.isEmpty then 0 else matching s u * logarithm s k (e :: v))

theorem atX_logarithm (hm : 6 ≤ m) {s : ℕ} (hs : s = 0 ∨ s = 2)
    (k : ℕ) (w : W) (hw : w.length ≤ 6) :
    (logarithm s k w).atX (invSize m) =
      ((m:ℂ) * invSize m ^ s * denom.atX (invSize m)) ^ w.length *
        wordLog (wordMatching m (m^s)) k w := by
  induction k generalizing w with
  | zero => simp [logarithm,wordLog]
  | succ k ih =>
    cases w with
    | nil => simp [logarithm,wordLog]
    | cons e w =>
      rw [logarithm,atX_sub,atX_matching hm hs _ hw,wordLog,mul_sub]
      congr 1
      apply atX_split
      intro u v huv
      simp only [List.length_cons] at hw
      split_ifs
      · simp
      rw [atX_mul,atX_matching hm hs u (by omega),ih _ (by simp; omega),
        show (e :: w).length = u.length + (e :: v).length by simp; omega,pow_add]
      ring

noncomputable def scale (m : ℕ) := invSize m * denom.atX (invSize m)

def ratio (w : W) :=
  mono (2 * (w.length - 1)) * logarithm 0 w.length w - logarithm 2 w.length w

theorem atX_ratio (hm : 6 ≤ m) (w : W) (hw : w.length ≤ 6) :
    (ratio w).atX (invSize m) = scale m ^ w.length * wordRatio m w := by
  cases w with
  | nil => simp [ratio,logarithm,wordRatio,wordLog]
  | cons e w =>
    rw [ratio,atX_sub,atX_mul,atX_mono,atX_logarithm hm (.inl rfl) _ _ hw,
      atX_logarithm hm (.inr rfl) _ _ hw,wordRatio,mul_sub,pow_zero,pow_zero,mul_one]
    have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he : (m:ℂ) * invSize m ^ 2 = invSize m := by unfold invSize; field_simp
    rw [he,scale]
    congr 1
    simp only [List.length_cons,Nat.add_sub_cancel,pow_mul,pow_succ,mul_pow,invSize,inv_pow]
    field_simp
    rw [one_pow,one_mul]

theorem wordRatio_short (hm : 6 ≤ m) (w : W) (hw : w.length < 2) :
    wordRatio m w = 0 := by
  match w with
  | [] => simp [wordRatio,wordLog]
  | [_] =>
    have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [wordRatio,wordLog,wordMatching,countProduct,splitWords]
    field_simp
    ring
  | _ :: _ :: _ => simp at hw

theorem wordPower_short (hm : 6 ≤ m) (r : ℕ) (w : W) (hw : w.length < 2*(r+1)) :
    wordPower m r w = 0 := by
  induction r generalizing w with
  | zero => exact wordRatio_short hm w hw
  | succ r ih =>
    have hz (l : W) : splitWords l (fun _ _ ↦ 0) = 0 := by
      induction l <;> simp_all only [splitWords,add_zero]
    rw [wordPower,← hz w]
    apply splitWords_congr
    intro u v huv
    by_cases h : v.length < 2
    · rw [wordRatio_short hm v h,mul_zero]
    rw [ih u (by omega),zero_mul]

def logPowers : ℕ → W → Formula
  | 0, w => ratio w
  | r+1, w => split w (fun u v ↦
      if u.length < 2*(r+1) ∨ v.length < 2 then 0 else logPowers r u * ratio v)

theorem atX_logPowers (hm : 6 ≤ m) (r : ℕ) (w : W) (hw : w.length ≤ 6) :
    (logPowers r w).atX (invSize m) = scale m ^ w.length * wordPower m r w := by
  induction r generalizing w with
  | zero => exact atX_ratio hm w hw
  | succ r ih =>
    rw [logPowers,wordPower]
    apply atX_split
    intro u v huv
    split
    · next h =>
        rcases h with h | h
        · simp [wordPower_short hm r u h]
        · simp [wordRatio_short hm v h]
    rw [atX_mul,ih u (by omega),atX_ratio hm v (by omega),← huv,pow_add]
    ring

end
end Sudoku.Mesh.Formula
