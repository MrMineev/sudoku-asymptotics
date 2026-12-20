module

public import Sudoku.RectanglePoisson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Poisson mass scale for the partial-stack comparison

Separate each row's balanced allocation probability. All powers of the
alphabet size cancel because the row totals sum to the grand total.
-/

namespace Sudoku.Rect
@[expose] public section
open Real
noncomputable section
variable {m k h a : ℕ}

theorem comparison_pos (m k h : ℕ) : 0 < comparison m k h := by
  have hp (n : ℕ) : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold comparison
  dsimp
  positivity

theorem mass_antitone : Antitone Mesh.mass := by
  apply antitone_nat_of_succ_le
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa [Mesh.mass,one_div] using inv_le_one_of_one_le₀ (one_le_exp (by norm_num : (0 : ℝ) ≤ 1))
  have hp : (1 + 1/(n : ℝ))^n ≤ exp 1 := by
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(n : ℝ)+1)
      (add_one_le_exp _) n
    rw [← exp_nat_mul,mul_one_div,div_self (by positivity),add_comm] at he
    exact he
  have ht : (((n:ℝ)+1)/exp 1)^n ≤ exp 1 * ((n:ℝ)/exp 1)^n := by
    rw [show ((n:ℝ)+1)/exp 1 = (1+1/(n:ℝ))*(n/exp 1) by field_simp, mul_pow]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  unfold Mesh.mass
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp
  linarith

theorem mass_unit (n : ℕ) : Mesh.mass n ≤ 1 := by
  simpa [Mesh.mass] using mass_antitone (Nat.zero_le n)

theorem row_mass (hm : 0 < m) (ha : 0 < a) :
    Mesh.mass a ^ m / Mesh.mass (m*a) =
      ((m*a).factorial : ℝ) / ((m : ℝ)^(m*a) * (a.factorial : ℝ)^m) := by
  have hp (n : ℕ) : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold Mesh.mass
  rw [div_pow,← pow_mul,mul_comm a m,Nat.cast_mul,mul_div_assoc,mul_pow]
  field_simp [hp]

theorem dummy_total (hh : h < m) (hk : k < m) :
    m*k + (m*(m-k)-h) = m^2-h := by
  have ht := Nat.le_mul_of_pos_right m (show 0 < m-k by omega)
  rw [Nat.mul_sub] at ht ⊢
  rw [sq]
  omega

theorem comparison_mass (hh : h < m) (hk : k < m) :
    let b := m*(m-k)-h
    comparison m k h =
      (Mesh.mass m ^ (k*m) * Mesh.mass b ^ m * Mesh.mass (volume m h)) /
        (Mesh.mass (m^2)^k * Mesh.mass (m*b) * Mesh.mass (m^2-h)^m) := by
  let b := m*(m-k)-h
  have hm := Nat.zero_lt_of_lt hh
  have hb : 0 < b := Nat.sub_pos_of_lt (hh.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  have hn : 0 < m^2-h := Nat.sub_pos_of_lt (hh.trans_le (Nat.le_self_pow (by decide) _))
  have ht : (m*m)*k + m*b = m*(m^2-h) := by
    rw [mul_assoc,← mul_add,dummy_total hh hk]
  have hp (n : ℕ) : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  dsimp only
  trans (Mesh.mass m ^ m / Mesh.mass (m*m))^k *
      (Mesh.mass b ^ m / Mesh.mass (m*b)) / (Mesh.mass (m^2-h)^m / Mesh.mass (m*(m^2-h)))
  · rw [row_mass hm hm,row_mass hm hb,row_mass hm hn,div_pow,mul_pow,← pow_mul,← pow_mul,
      mul_comm m k,← ht,pow_add]
    unfold comparison b
    dsimp only
    rw [sq m]
    field_simp [hp]
    rw [sq] at ht
    exact congrArg (fun n : ℕ ↦ (n.factorial : ℝ)) ht
  · rw [div_pow,← pow_mul,mul_comm m k,← sq m]
    unfold volume b
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring

theorem comparison_bounds (hh : h < m) (hk : k < m) :
    Mesh.mass m ^ (k*m) ≤ comparison m k h * (3 * (m : ℝ)^3) ∧
    comparison m k h ≤ Mesh.mass m ^ (k*m) * (3 * (m : ℝ)^2)^(k+m) := by
  let b := m*(m-k)-h
  have hm := Nat.zero_lt_of_lt hh
  have hb : 0 < b := Nat.sub_pos_of_lt (hh.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  have he : b ≤ m^2-h := by rw [← dummy_total hh hk]; exact Nat.le_add_left _ _
  have hv : m*b ≤ volume m h := Nat.mul_le_mul_left m he
  have hl : volume m h ≤ m^3 := by
    rw [pow_succ' m 2]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hp (n : ℕ) : 0 < Mesh.mass n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [Mesh.mass]
    exact Mesh.mass_pos hn
  have h₁ := hp (m^2)
  have h₂ := hp (m*b)
  have h₃ := hp (m^2-h)
  have h₄ := hp m
  have hd : 0 < Mesh.mass (m^2)^k * Mesh.mass (m*b) * Mesh.mass (m^2-h)^m := by
    positivity
  rw [comparison_mass hh hk]
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    have ht : 1 ≤ Mesh.mass (volume m h) * (3 * (m:ℝ)^3) := by
      have ha := Mesh.mass_lower (pow_pos hm 3)
      rw [Nat.cast_pow,mul_comm] at ha
      exact ha.trans (mul_le_mul_of_nonneg_right (mass_antitone hl) (by positivity))
    have hu : Mesh.mass (m^2)^k * Mesh.mass (m*b) ≤ 1 :=
      (mul_le_of_le_one_left (hp _).le (pow_le_one₀ (hp _).le (mass_unit _))).trans (mass_unit _)
    rw [mul_assoc (Mesh.mass m ^ (k*m) * _),mul_assoc (Mesh.mass m ^ (k*m))]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hp _).le _)
    exact (mul_le_of_le_one_left (pow_nonneg (hp _).le _) hu).trans
      ((pow_le_pow_left₀ (hp _).le (mass_antitone he) _).trans
        (le_mul_of_one_le_right (pow_nonneg (hp _).le _) ht))
  · rw [div_le_iff₀ hd]
    have ht : 1 ≤ 3 * (m:ℝ)^2 * Mesh.mass (m^2) := by
      simpa using Mesh.mass_lower (pow_pos hm 2)
    have hu : 1 ≤ 3 * (m:ℝ)^2 * Mesh.mass (m^2-h) :=
      ht.trans (mul_le_mul_of_nonneg_left (mass_antitone (Nat.sub_le _ _)) (by positivity))
    have ha : Mesh.mass b ^ m ≤ (3 * (m:ℝ)^2 * Mesh.mass (m^2-h))^m :=
      pow_le_pow_left₀ (hp _).le ((mass_unit _).trans hu) _
    calc
      _ ≤ Mesh.mass m ^ (k*m) * (3 * (m:ℝ)^2 * Mesh.mass (m^2-h))^m * Mesh.mass (m*b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (pow_nonneg (hp _).le _))
          (mass_antitone hv) (hp _).le (by positivity)
      _ ≤ _ * (3 * (m:ℝ)^2 * Mesh.mass (m^2))^k :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht)
      _ = _ := by rw [pow_add,mul_pow,mul_pow]; ring

end
end
end Sudoku.Rect
