module

public import Sudoku.RectangleMass
public import Sudoku.Damping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Damping with forbidden letters

For each pair of columns at least `m² - 2h` symbols see both. For these
symbols a recorded row survives intact and at least half the dummy copies
survive. Group the energy of each smaller square by the two opposite cells.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m k h : ℕ} {z : Array m k} {f : Placement m h} {s : Symbol m}

def cross (z : Array m k) (e d : Index m k) :=
  ‖z e * z d - z (d.1,e.2) * z (e.1,d.2)‖^2

def energy (z : Array m k) : ℝ :=
  ∑ e, ∑ d, copies m e.1 * (copies m d.1 : ℝ) * cross z e d

def mult (b : Fin k ↪ Allowed f s) (e : Index m k) : ℝ :=
  if permits f s e.2 then freq (slot b) e.1 else 0

def localEnergy (b : Fin k ↪ Allowed f s) (z : Array m k) : ℝ :=
  ∑ e, ∑ d, mult b e * mult b d * cross z e d

theorem grouped (b : Fin k ↪ Allowed f s) (g : Index m k → ℝ) :
    (∑ i : Allowed f s, ∑ j, g (slot b j,i.val)) = ∑ e, mult b e * g e := by
  conv_rhs => rw [Fintype.sum_prod_type,sum_comm]
  let G (c : Fin m) := ∑ r, (freq (slot b) r : ℝ) * g (r,c)
  trans ∑ i : Allowed f s, G i.val
  · apply sum_congr rfl
    intro i _
    simp only [G,freq_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
    rw [sum_comm]
    simp
  rw [← sum_subtype (univ.filter (permits f s)) (by intro c; simp [permits]) G,sum_filter]
  apply sum_congr rfl
  intro c _
  by_cases hc : permits f s c <;> simp [hc,mult,G]

theorem local_damping (hm : 0 < m) (hu : ∀ e, ‖z e‖ = 1) (b : Fin k ↪ Allowed f s) :
    ‖factor f s z‖ * exp (localEnergy b z / (128 * (m : ℝ)^3)) ≤ 1 := by
  let n := Fintype.card (Allowed f s)
  let a : Fin n ≃ Allowed f s := (Fintype.equivFin _).symm
  let B := (expanded b z).submatrix a a
  have hp : B.permanent = (expanded b z).permanent := by
    rw [Matrix.permanent,Matrix.permanent,← Equiv.sum_comp a.permCongr
      (fun σ ↦ ∏ i, expanded b z (σ i) i)]
    apply sum_congr rfl
    intro σ _
    rw [← Equiv.prod_comp a (fun i ↦ expanded b z (a.permCongr σ i) i)]
    simp only [B,Equiv.permCongr_apply,Equiv.symm_apply_apply,Matrix.submatrix_apply]
  have he (g : Index m k → ℝ) :
      (∑ i, ∑ j, g (slot b (a j),(a i).val)) = ∑ e, mult b e * g e := by
    rw [← grouped b,← Equiv.sum_comp a]
    exact sum_congr rfl fun i _ ↦ Equiv.sum_comp a (fun j ↦ g (slot b j,(a i).val))
  have hd : rectEnergy B = localEnergy b z := by
    have hl (i j) : load B i j = ∑ d, mult b d * cross z (slot b (a j),(a i).val) d :=
      he (cross z (slot b (a j),(a i).val))
    simp only [rectEnergy,hl,localEnergy,mul_assoc,← mul_sum]
    exact he (fun e ↦ ∑ d, mult b d * cross z e d)
  have hn : n ≤ m := by unfold n; rw [allowed_card]; split <;> omega
  have ht : 1/(128 * (m:ℝ)^3) * (n:ℝ)^3 ≤ 1/128 := by
    rw [div_mul_eq_mul_div,one_mul]
    field_simp
    gcongr
  have hb : UnitPhase B := fun _ _ ↦ hu _
  have hx := permanent_damping hb (by positivity) ht
  rw [hp,hd,one_div,inv_mul_eq_div] at hx
  rw [factor_eq b,norm_div,Complex.norm_natCast,div_mul_eq_mul_div,div_le_one
    (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  exact hx

theorem mult_lower (hk : k+1 < m) (b : Fin k ↪ Allowed f s) (e : Index m k)
    (he : permits f s e.2) : (copies m e.1 : ℝ) ≤ 2 * mult b e := by
  rw [mult,ite_eq_left he]
  have hn : m-1 ≤ Fintype.card (Allowed f s) := by rw [allowed_card]; split <;> omega
  have ht : copies m e.1 ≤ 2 * freq (slot b) e.1 := by
    cases e.1 with
    | none => rw [copies,freq_none]; omega
    | some i => rw [copies,freq_slot]; decide
  exact_mod_cast ht

theorem both_available (hm : 4 ≤ m) (hh : h < m) (f : Placement m h) (c d : Fin m) :
    m^2 ≤ 2 * (univ.filter fun s ↦ permits f s c ∧ permits f s d).card := by
  let S (i) := univ.filter fun s ↦ permits f s i
  have he (i) : (S i).card = m^2-h := by simpa [S] using available f i
  have hu : (S c ∪ S d).card ≤ m^2 := by
    simpa [Symbol] using card_le_univ (S c ∪ S d)
  rw [show (univ.filter fun s ↦ permits f s c ∧ permits f s d) = S c ∩ S d by
    ext; simp [S]]
  have ht := card_union_add_card_inter (S c) (S d)
  rw [he,he] at ht
  have hl : 4*m ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right m hm
  omega

theorem mult_sum (hm : 4 ≤ m) (hh : h < m) (hk : k+1 < m) (b : Draw f k)
    (e d : Index m k) : (m:ℝ)^2 * (copies m e.1 * (copies m d.1 : ℝ)) ≤
      8 * ∑ s, mult (b s) e * mult (b s) d := by
  let T := univ.filter fun s ↦ permits f s e.2 ∧ permits f s d.2
  have ht : (m:ℝ)^2 ≤ 2 * T.card := by exact_mod_cast both_available hm hh f e.2 d.2
  have hp (s) (i : Index m k) : 0 ≤ mult (b s) i := by
    unfold mult; split <;> positivity
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
  rw [mul_assoc,← nsmul_eq_mul,← sum_const, mul_sum,show (8:ℝ) = 2*4 by norm_num]
  rw [← mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  refine le_trans (b := ∑ s ∈ T, 4 * (mult (b s) e * mult (b s) d)) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ ↦
      mul_nonneg (by norm_num) (mul_nonneg (hp s e) (hp s d))))
  apply sum_le_sum
  intro s hs
  obtain ⟨he,hd⟩ := (mem_filter.mp hs).2
  exact (mul_le_mul (mult_lower hk (b s) e he) (mult_lower hk (b s) d hd)
    (by positivity) (mul_nonneg (by norm_num) (hp _ _))).trans_eq (by ring)

theorem energy_sum (hm : 4 ≤ m) (hh : h < m) (hk : k+1 < m) (b : Draw f k) (z : Array m k) :
    (m:ℝ)^2 * energy z ≤ 8 * ∑ s, localEnergy (b s) z := by
  unfold energy localEnergy
  conv_rhs =>
    rw [sum_comm]
    arg 2
    arg 2
    ext e
    rw [sum_comm]
  simp only [mul_sum]
  apply sum_le_sum
  intro e _
  apply sum_le_sum
  intro d _
  rw [← mul_assoc,← mul_sum,← sum_mul,← mul_assoc (8:ℝ)]
  exact mul_le_mul_of_nonneg_right (mult_sum hm hh hk b e d) (sq_nonneg _)

theorem damping (hm : 4 ≤ m) (hh : h < m) (hk : k+1 < m)
    (hu : ∀ e, ‖z e‖ = 1) (f : Placement m h) :
    ‖integrand f z‖ ≤ exp (-(energy z / (1024 * (m:ℝ)))) := by
  obtain ⟨b,_⟩ := generating_permanents (by omega : k < m) f z
  have ht := prod_le_prod₀ (s := univ) (fun s _ ↦ mul_nonneg (norm_nonneg _) (exp_pos _).le)
    (fun s _ ↦ local_damping (by omega) hu (b s))
  rw [prod_mul_distrib,← norm_prod,← generating_product,← exp_sum,prod_const_one] at ht
  have he : energy z / (1024 * (m:ℝ)) ≤
      ∑ s, localEnergy (b s) z / (128 * (m:ℝ)^3) := by
    have hp : 0 < m := by omega
    simp only [div_eq_mul_inv,← sum_mul]
    field_simp
    linarith [energy_sum hm hh hk b z]
  have hn : ‖monomial z (target m k h)‖ = 1 := by simp [monomial,norm_prod,hu]
  rw [integrand,norm_div,hn,div_one,exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (norm_nonneg _)).trans ht

end
end
end Sudoku.Rect
