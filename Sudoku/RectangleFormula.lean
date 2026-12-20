module

public import Sudoku.RectangleSample
public import Sudoku.RectangleDependence
public import Sudoku.Reduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Main term at every height and finite transfer of the logarithmic errors -/

namespace Sudoku.Rect
@[expose] public section
open Real Filter Topology
open scoped Classical
noncomputable section
variable {m k h : ℕ}

def full (m : ℕ) := skeletonMain m * exp (exponent m)

def comparison (m k h : ℕ) : ℝ :=
  let b := m*(m-k)-h
  ((m^2).factorial : ℝ)^k * (m*b).factorial * ((m^2-h).factorial : ℝ)^m /
    ((m*(m^2-h)).factorial * (m.factorial : ℝ)^(k*m) * (b.factorial : ℝ)^m)

def correction (m k h : ℕ) : ℝ :=
  let t : ℝ := h / (m : ℝ)
  let d := m - (k : ℝ) - t
  let z := t*(1-t);
  -(k : ℝ)/2 + k/(4*(m : ℝ)) + k/(6*(m : ℝ)^2) + k*z/(2*m*d) + z^2/(4*m*d^2)

def approx (m k h : ℕ) : ℝ :=
  if k = 0 then 1 else
  if k = m then full m else
  if k+1 = m then full m * (m.descFactorial h : ℝ)^m / (m^2).descFactorial (m*h)
  else multiplicity m k h * comparison m k h * exp (correction m k h)

def mainTerm (m k h : ℕ) : ℝ :=
  (full m * (m.factorial : ℝ)^(m^2))^k * ((m.factorial : ℝ)^(m*h) * approx m h 0) *
    (approx m k h / (Fintype.card (X m) : ℝ)^k)^m

def Feasible (m k h : ℕ) := h < m ∧ k ≤ m ∧ (h = 0 ∨ k < m)

def heightCount (m H : ℕ) := count m (H/m) (H%m)
def heightMain (m H : ℕ) := mainTerm m (H/m) (H%m)

/-- Uniformity: the height may be chosen afresh at every order. -/
def Statement : Prop :=
  ∀ H : ℕ → ℕ, (∀ᶠ m in atTop, H m ≤ m^2) →
    Tendsto (fun m ↦ (heightCount m (H m) : ℝ) / heightMain m (H m)) atTop (𝓝 1)

theorem feasible_height {H : ℕ} (hm : 0 < m) (hH : H ≤ m^2) :
    Feasible m (H/m) (H%m) := by
  have hd := Nat.mod_lt H hm
  by_cases he : H = m^2
  · subst H
    simp [Feasible, sq, Nat.mul_div_cancel _ hm, hm]
  have hl : H / m < m := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [← sq]; omega)
  exact ⟨hd,hl.le,Or.inr hl⟩

theorem U_approx (hf : Feasible m k h) (r e : ℝ)
    (hr : (skeletonCount m : ℝ) = full m * exp r)
    (he : 0 < k → k+1 < m →
      prob m k h = comparison m k h * exp (correction m k h + e)) :
    (U m k h : ℝ) = approx m k h *
      exp (if k = 0 then 0 else if m ≤ k+1 then r else e) := by
  obtain ⟨hh,hk,hl⟩ := hf
  unfold approx
  split
  · subst k; simp [U_empty hh.le]
  · rename_i hn
    split
    · subst k
      have hz : h = 0 := hl.resolve_right (lt_irrefl _)
      rw [hz, U_zero, T_full, hr, ite_eq_left (Nat.le_succ _)]
    · split
      · rename_i hs
        subst m
        have hp : (0 : ℝ) < ((k+1)^2).descFactorial ((k+1)*h) :=
          Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by rw [sq]; exact Nat.mul_le_mul_left _ hh.le))
        have ht := congrArg Nat.cast (α := ℕ) (β := ℝ) (U_last hh.le)
        push_cast at ht
        rw [hr] at ht
        rw [ite_eq_left (le_refl _)]
        field_simp
        convert ht using 1
        ring
      · rw [ite_eq_right (by omega : ¬ m ≤ k+1), U_prob hh.le (by omega),
          he (by omega) (by omega), exp_add]
        ring

theorem ratio_exact (hf : Feasible m k h) [NeZero m] (r u v : ℝ)
    (hr : (skeletonCount m : ℝ) = full m * exp r)
    (hu : (U m k h : ℝ) = approx m k h * exp u)
    (hv : (T m h : ℝ) = approx m h 0 * exp v) :
    (count m k h : ℝ) / mainTerm m k h = exp (k*r+v+m*u) * Q m k h := by
  obtain ⟨hh,hk,hl⟩ := hf
  have hp : 0 < approx m k h := pos_of_mul_pos_left
    (hu ▸ Nat.cast_pos.mpr (U_pos hh.le hk hl)) (exp_pos _).le
  have ht : 0 < approx m h 0 := pos_of_mul_pos_left
    (hv ▸ Nat.cast_pos.mpr (T_pos hh.le)) (exp_pos _).le
  have hb : 0 < full m := pos_of_mul_pos_left
    (hr ▸ Nat.cast_pos.mpr (skeleton_pos m)) (exp_pos _).le
  have hx : 0 < (Fintype.card (X m) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨xWord (reference m)⟩)
  have ha := Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos m)
  apply (div_eq_iff (show 0 < mainTerm m k h by unfold mainTerm; positivity).ne').mpr
  rw [count_exact hh.le hk hl, band_count, Nat.cast_mul, Nat.cast_pow, hr, hv, scale, hu,
    exp_add, exp_add, exp_nat_mul, exp_nat_mul]
  simp only [mainTerm, mul_pow, div_pow]
  ring

end
end
end Sudoku.Rect
