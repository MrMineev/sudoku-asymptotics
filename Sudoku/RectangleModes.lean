module

public import Sudoku.RectangleProduct
public import Sudoku.Comparison
import Mathlib.Tactic.Ring

/-! # Exact margins and Fourier support of a rectangular invariant test -/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {f : Placement m h} {ζ : ℂ}

abbrev Line (m k : ℕ) := Option (Fin k) ⊕ Fin m

def deg (d : Index m k → ℕ) : Line m k → ℕ
  | .inl r => ∑ c, d (r,c)
  | .inr c => ∑ r, d (r,c)

def Margins (h : ℕ) (d : Index m k → ℕ) := deg d = deg (target m k h)

theorem target_col (hh : h < m) (hk : k < m) (c : Fin m) :
    deg (target m k h) (.inr c) = m^2-h := by
  rw [deg,Fintype.sum_option]
  simp only [target,sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hl : m ≤ m*(m-k) := Nat.le_mul_of_pos_right _ (by omega)
  rw [sq, Nat.mul_sub,mul_comm k m]
  rw [Nat.mul_sub] at hl
  omega

theorem profile_margins (hh : h < m) (hk : k < m) (a : Draw f k) :
    Margins h (profile a) := by
  have he (i : Fin k) : deg (profile a) (.inl (some i)) =
      deg (target m k h) (.inl (some i)) := by
    rw [deg,row_sum,deg]; simp [target,sq]
  have hc (c : Fin m) : deg (profile a) (.inr c) = deg (target m k h) (.inr c) :=
    (col_sum a c).trans (target_col hh hk c).symm
  funext l
  rcases l with (_|i)|c
  · have ht := sum_congr (s₁ := univ) rfl fun c _ ↦ hc c
    unfold deg at ht
    rw [sum_comm, sum_comm (f := fun c r ↦ target m k h (r,c)),
      Fintype.sum_option,Fintype.sum_option] at ht
    exact Nat.add_right_cancel (ht.trans (congrArg (_ + ·)
      (sum_congr rfl fun i _ ↦ (he i).symm)))
  · exact he i
  · exact hc c

def through (l : Line m k) (e : Index m k) :=
  match l with
  | .inl r => e.1 = r
  | .inr c => e.2 = c

def shift (l : Line m k) (u : ℂ) (z : Array m k) : Array m k :=
  fun e ↦ z e * if through l e then u else 1

def Invariant (F : Array m k → ℂ) : Prop :=
  ∀ l u, u ≠ 0 → ∀ z, F (shift l u z) = F z

theorem monomial_shift (l : Line m k) (u : ℂ) (z : Array m k) (d : Index m k → ℕ) :
    monomial (shift l u z) d = monomial z d * u ^ deg d l := by
  simp only [monomial,shift,mul_pow,prod_mul_distrib]
  congr 1
  rw [Fintype.prod_prod_type]
  cases l with
  | inl r =>
    rw [prod_eq_single r]
    · simp [through,deg,prod_pow_eq_pow_sum]
    · intro i _ hi; simp [through,hi]
    · simp
  | inr c =>
    rw [prod_comm,prod_eq_single c]
    · simp [through,deg,prod_pow_eq_pow_sum]
    · intro i _ hi; simp [through,hi]
    · simp

theorem generating_shift (hh : h < m) (hk : k < m) (f : Placement m h)
    (l : Line m k) (u : ℂ) (z : Array m k) :
    generating f (shift l u z) = generating f z * u ^ deg (target m k h) l := by
  simp only [generating, monomial_shift, fun a : Draw f k ↦
    congrFun (profile_margins hh hk a) l, ← sum_mul, mul_div_right_comm]

theorem integrand_invariant (hh : h < m) (hk : k < m) (f : Placement m h) :
    Invariant (k := k) (integrand f) := by
  intro l u hu z
  rw [integrand,generating_shift hh hk,monomial_shift,
    mul_div_mul_right _ _ (pow_ne_zero _ hu)]
  rfl

def mode (ζ : ℂ) (q h : ℕ) (F : Array m k → ℂ) (d : Index m k → ℕ) :=
  ∑ w : Index m k → Fin q, F (phase ζ w) *
    (monomial (phase ζ w) d / monomial (phase ζ w) (target m k h))

theorem mode_line (hz : IsPrimitiveRoot ζ q) (hq : 1 < q)
    {F : Array m k → ℂ} (hf : Invariant F) {d : Index m k → ℕ}
    (hne : mode ζ q h F d ≠ 0) (l : Line m k)
    (hd : deg d l < q) (ht : deg (target m k h) l < q) :
    deg d l = deg (target m k h) l := by
  have : NeZero q := ⟨by omega⟩
  let a : Index m k → Fin q := fun e ↦ if through l e then ⟨1,hq⟩ else 0
  have he (w : Index m k → Fin q) :
      phase ζ (Equiv.addRight a w) = shift l ζ (phase ζ w) := by
    funext e
    change ζ ^ (w e + a e).val = _
    rw [root_add hz]
    by_cases hn : through l e <;> simp [a,hn,shift,phase]
  have hw : mode ζ q h F d = mode ζ q h F d *
      (ζ ^ deg d l / ζ ^ deg (target m k h) l) := by
    unfold mode
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight a)]
    rw [sum_mul]
    apply sum_congr rfl
    intro w _
    rw [he,hf _ _ (hz.ne_zero (NeZero.ne q)),monomial_shift,monomial_shift]
    ring
  have ho := mul_left_cancel₀ hne ((mul_one _).trans hw)
  exact hz.pow_inj hd ht ((div_eq_one_iff_eq
    (pow_ne_zero _ (hz.ne_zero (NeZero.ne q)))).mp ho.symm)

theorem mode_margins (hz : IsPrimitiveRoot ζ q) (hq : m^3 < q)
    (hh : h < m) (hk : k < m) {F : Array m k → ℂ} (hf : Invariant F)
    {d : Index m k → ℕ} (hd : ∀ e, d e ≤ m^2)
    (hne : mode ζ q h F d ≠ 0) : Margins h d := by
  have hm := Nat.zero_lt_of_lt hh
  have hu (b : Index m k → ℕ) (hb : ∀ e, b e ≤ m^2) (l : Line m k) : deg b l < q := by
    apply lt_of_le_of_lt _ hq
    rcases l with r|c
    · refine (sum_le_sum (s := univ) fun c _ ↦ hb (r,c)).trans ?_
      simp [pow_succ']
    · refine (sum_le_sum (s := univ) fun r _ ↦ hb (r,c)).trans ?_
      simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, smul_eq_mul]
      rw [pow_succ' m 2]
      exact Nat.mul_le_mul_right _ hk
  have ht (e : Index m k) : target m k h e ≤ m^2 := by
    rcases e with ⟨_|i,c⟩
    · exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul_left _ (Nat.sub_le m k)).trans (sq m).symm.le)
    · exact Nat.le_self_pow (by decide : 2 ≠ 0) m
  exact funext fun l ↦ mode_line hz ((Nat.one_le_pow _ _ hm).trans_lt hq)
    hf hne l (hu _ hd l) (hu _ ht l)

end
end
end Sudoku.Rect
