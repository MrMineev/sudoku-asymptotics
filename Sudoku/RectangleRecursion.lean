module

public import Sudoku.RectangleCircuit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Denominator clearing through the log, exponential and moment recursions -/

namespace Sudoku.Rect.Circuit
@[expose] public section
open Mesh Finset
variable {m k h : ℕ}

def split : W → (W → W → Circuit) → Circuit
  | [], F => F [] []
  | e :: w, F => split w (fun u v ↦ F (e :: u) v) + split w (fun u v ↦ F u (e :: v))

theorem ev_split (w : W) {c : ℂ} {F : W → W → Circuit} {G : W → W → ℂ}
    (he : ∀ u v, u.length + v.length = w.length → (F u v).ev m k h = c * G u v) :
    (split w F).ev m k h = c * splitWords w G := by
  induction w generalizing F G with
  | nil => exact he [] [] rfl
  | cons e w ih =>
    rw [split,ev_add,splitWords,mul_add]
    congr 1 <;> apply ih <;> intro u v huv <;>
      exact he _ _ (by simp only [List.length_cons]; omega)

def logTerm (A : W → Circuit) : ℕ → W → Circuit
  | 0, _ => 0
  | _+1, [] => 0
  | r+1, e :: w => A (e :: w) - split w (fun u v ↦
      if u.isEmpty then 0 else A u * logTerm A r (e :: v))

theorem ev_logTerm {A : W → Circuit} {B : W → ℂ} {c : ℂ}
    (ha : ∀ w : W, w.length ≤ 6 → (A w).ev m k h = c^w.length * B w)
    (r : ℕ) (w : W) (hw : w.length ≤ 6) :
    (logTerm A r w).ev m k h = c^w.length * wordLog B r w := by
  induction r generalizing w with
  | zero => simp [logTerm,wordLog]
  | succ r ih =>
    cases w with
    | nil => simp [logTerm,wordLog]
    | cons e w =>
      rw [logTerm,ev_sub,ha _ hw,wordLog,mul_sub]
      congr 1
      apply ev_split
      intro u v huv
      simp only [List.length_cons] at hw
      split_ifs
      · simp
      rw [ev_mul,ha u (by omega),ih _ (by simp; omega),
        show (e :: w).length = u.length + (e :: v).length by simp; omega,pow_add]
      ring

def difference (w : W) :=
  (M*M-M*H) * logTerm full w.length w +
    H*(M-num (w.map Prod.snd).toFinset.card) * logTerm partialTerm w.length w -
    logTerm table w.length w

theorem ev_difference (hm : 12 ≤ m) (hh : h < m) (hk : k < m) (w : W) (hw : w.length ≤ 6) :
    (difference w).ev m k h = (matchingBase m h : ℂ)^w.length * modelLog m k h w := by
  have hl : (w.map Prod.snd).toFinset.card ≤ m :=
    (card_le_univ _).trans (by simp; omega)
  have hu : m*h ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hh.le
  simp only [difference,ev_sub,ev_add,ev_mul,ev_M,ev_H hh,ev_num,
    ev_logTerm (ev_full hm hh hk) _ w hw,ev_logTerm (ev_partial hm hh hk) _ w hw,
    ev_logTerm (ev_table hm hh k) _ w hw,modelLog,Nat.cast_sub hu,Nat.cast_mul,
    Nat.cast_sub hl,Nat.cast_pow]
  ring

def exponential : ℕ → W → Circuit
  | _, [] => 1
  | 0, _ :: _ => 0
  | r+1, e :: w => split w (fun u v ↦ exponential r u * difference (e :: v))

theorem ev_exponential (hm : 12 ≤ m) (hh : h < m) (hk : k < m)
    (r : ℕ) (w : W) (hw : w.length ≤ 6) :
    (exponential r w).ev m k h =
      (matchingBase m h : ℂ)^w.length * wordExp (modelLog m k h) r w := by
  induction r generalizing w with
  | zero => cases w <;> simp [exponential,wordExp]
  | succ r ih =>
    cases w with
    | nil => simp [exponential,wordExp]
    | cons e w =>
      rw [exponential,wordExp]
      apply ev_split
      intro u v huv
      simp only [List.length_cons] at hw
      rw [ev_mul,ih u (by omega),ev_difference hm hh hk _ (by simp; omega),
        show (e :: w).length = u.length + (e :: v).length by simp; omega,pow_add]
      ring

def moment (a : Circuit) : ℕ → Circuit
  | 0 => 1
  | 1 => 0
  | n+2 => (0 - num (n+1)) * a * (moment a (n+1) + mean * moment a n)

theorem ev_moment (hh : h < m) {a : Circuit} {μ : ℕ} (hp : 0 < μ)
    (ha : a.ev m k h * μ = rowMean m k h) (n : ℕ) :
    (moment a n).ev m k h = (rowMean m k h : ℂ)^n * exactMoment μ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [moment,exactMoment]
  | one => simp [moment,exactMoment]
  | more n ih ik =>
    have hu : (μ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [moment,ev_mul,ev_mul,ev_sub,ev_zero,ev_num,ev_add,ik,ev_mul,ev_mean hh,ih,
      exactMoment,Nat.cast_add,Nat.cast_one,← ha,pow_succ,pow_succ]
    field_simp
    ring

def moments := counts (fun e : Index 3 3 ↦ moment (row 1 D e.1))

theorem ev_moments (hh : h < m) (hk : k+1 < m) (w : W) :
    (moments w).ev m k h = (rowMean m k h : ℂ)^w.length * modelMoment m k h w := by
  have hp : 0 < m := by omega
  have he (e : Index 3 3) (n : ℕ) :
      (moment (row 1 D e.1) n).ev m k h =
        (rowMean m k h : ℂ)^n * exactMoment (byRow (m*(m-k)-h) m e.1) n := by
    apply ev_moment hh
    · cases e.1
      · exact hp.trans_le (rowMean_bounds hh hk).1
      · exact hp
    · cases e.1
      · simp [row,byRow,rowMean]
      · rw [row,byRow,mul_comm,← ev_M m k h,← ev_mul]
        exact ev_mean hh k
  simp only [moments,ev_counts,he,prod_mul_distrib,prod_pow_eq_pow_sum,
    List.sum_toFinset_count_eq_length,modelMoment,momentProduct]

def term (w : W) := moments w * exponential w.length w

theorem ev_term (hm : 12 ≤ m) (hh : h < m) (hk : k+1 < m)
    {n : ℕ} (hn : n ≤ 6) (t : Fin n → Index 3 3) :
    (term (List.ofFn t).reverse).ev m k h = (clearBase m k h : ℂ)^n * modelTerm m k h t := by
  have hw : (List.ofFn t).reverse.length = n := by simp
  rw [term,ev_mul,ev_moments hh hk,ev_exponential hm hh (by omega) _ _ (hw.le.trans hn),
    modelTerm,clearBase,Nat.cast_mul,mul_pow]
  simp only [hw]
  ring

end
end Sudoku.Rect.Circuit
