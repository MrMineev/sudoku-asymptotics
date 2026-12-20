module

public import Sudoku.LinearEnergy

/-! # Absolute mesh bound with part of the rectangle decay returned at large energy -/

namespace Sudoku.Pinning
@[expose] public section
open Mesh Real Network Masking Finset
open scoped Classical
noncomputable section
variable {k q : ℕ} {ζ : ℂ} {z : Cell k → ℂ}

def excess (D : ℝ) := if 40 ≤ D then D else 0

def lifted (z : Cell k → ℂ) := modulus z * exp (excess (decay z))

theorem lifted_nn (z : Cell k → ℂ) : 0 ≤ lifted z := by unfold lifted modulus; positivity

theorem lifted_tail (hz : ∀ e, ‖z e‖ = 1) (hd : 40 ≤ decay z) :
    lifted z ≤ exp (-40 - 2 * decay z) := by
  have hk : 0 < k := by
    by_contra! h
    have he := Nat.eq_zero_of_le_zero h
    subst k
    norm_num [decay] at hd
  have ha : UnitPhase (permMatrix z) := fun i j ↦ hz (j,i)
  have ht : 1/(128 * (k:ℝ)^3) * (k:ℝ)^3 ≤ 1/128 := by field_simp; exact le_rfl
  have h := permanent_damping ha (by positivity) ht
  rw [show 1/(128 * (k:ℝ)^3) * rectEnergy (permMatrix z) = 4 * decay z by
    unfold decay; ring] at h
  have hp : modulus z ≤ exp (-(4*decay z)) := by
    rw [modulus,exp_neg,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
    exact h
  rw [lifted,excess,ite_eq_left hd]
  apply (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

theorem lifted_le (hz : ∀ e, ‖z e‖ = 1) : lifted z ≤ 1 := by
  by_cases hd : 40 ≤ decay z
  · exact (lifted_tail hz hd).trans (exp_le_one_iff.mpr (by linarith))
  simpa [lifted,excess,hd] using modulus_le hz

theorem lifted_split (hz : ∀ e, ‖z e‖ = 1) :
    lifted z ^ (k^2) ≤ ‖integrand z‖ + exp (-40 * (k:ℝ)^2) * damping z := by
  by_cases hd : 40 ≤ decay z
  · have hk : 0 < k := by
      by_contra! h
      have he := Nat.eq_zero_of_le_zero h
      subst k
      norm_num [decay] at hd
    apply le_add_of_nonneg_of_le (norm_nonneg _)
    apply (pow_le_pow_left₀ (lifted_nn z) (lifted_tail hz hd) _).trans_eq
    rw [← exp_nat_mul,Nat.cast_pow,damping,← exp_add,decay]
    congr 1
    field_simp
    ring
  rw [lifted,excess,ite_eq_right hd,exp_zero,mul_one,modulus_pow hz]
  exact le_add_of_nonneg_right (by unfold damping; positivity)

private theorem small_mesh [NeZero q] (hz : IsPrimitiveRoot ζ q) (hk : k < 100000) :
    average ζ q (fun z : Cell k → ℂ ↦ lifted z ^ (k^2)) ≤
      Mesh.mass k ^ (k^2) * exp (10^12 * (k:ℝ)) := by
  have hq := NeZero.pos q
  apply le_trans (b := 1)
  · rw [average,div_le_iff₀ (by positivity)]
    apply (sum_le_sum fun f _ ↦ pow_le_one₀ (lifted_nn (phase ζ f))
      (lifted_le (fun e ↦ by simp [phase,hz.norm'_eq_one (NeZero.ne q)])) (n := k^2)).trans_eq
    simp [show Fintype.card (Cell k) = k^2 by simp [Cell,sq]]
  by_cases h : k = 0
  · simp [h]
  have hp := Nat.pos_of_ne_zero h
  have hm := Mesh.mass_pos hp
  have he := one_le_pow₀ (Mesh.mass_lower hp) (n := k^2)
  rw [mul_comm,mul_pow] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← exp_log (by positivity : 0 < 3*(k:ℝ)),← exp_nat_mul,Nat.cast_pow,exp_le_exp,
    sq,mul_assoc,mul_comm (10^12:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu : (k:ℝ) < 100000 := by exact_mod_cast hk
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 3*(k:ℝ))
  nlinarith

private theorem tail_mesh [NeZero q] (hz : IsPrimitiveRoot ζ q)
    (hk : 100000 ≤ k) (hq : 4*k < q) :
    average ζ q (fun z : Cell k → ℂ ↦ exp (-40 * (k:ℝ)^2) * damping z) ≤
      Mesh.mass k ^ (k^2) * exp (2 * log q * k) := by
  have hp := NeZero.pos q
  have hk' : 0 < k := by omega
  have hm := mass_pos hk'
  have ht : (((q:ℝ)^k)^2) = exp (2 * log q * k) := by
    rw [show 2 * log q * k = 2 * ((k:ℝ) * log q) by ring,
      show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_nat_mul,exp_nat_mul,exp_log (by positivity)]
  rw [average,div_le_iff₀ (by positivity),← mul_sum]
  apply (mul_le_mul_of_nonneg_left (pivot_sum hz hk') (exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ (exp_pos _).le) (wide hz hk hq) _) (sq_nonneg _))
    (exp_pos _).le).trans
  rw [ht,mul_pow,mul_pow,← exp_nat_mul,Nat.cast_pow]
  have h : exp (-40 * (k:ℝ)^2) * exp ((k:ℝ)^2*6) ≤ 1 := by
    rw [← exp_add,exp_le_one_iff]
    linarith [sq_nonneg (k:ℝ)]
  apply le_trans _ (mul_le_of_le_one_left (by positivity) h)
  exact le_of_eq (by ring)

theorem lifted_mesh : ∃ B : ℝ, 0 ≤ B ∧ ∀ k q : ℕ, 16*k^2 ≤ q → ∀ ζ : ℂ,
    IsPrimitiveRoot ζ q → 0 < q →
    average ζ q (fun z : Cell k → ℂ ↦ lifted z ^ (k^2)) ≤
      Mesh.mass k ^ (k^2) * exp (allowance B q k) := by
  obtain ⟨B,hB,ht⟩ := total_bound
  refine ⟨B+10^12,by positivity,fun k q hq ζ hz hp ↦ ?_⟩
  let _ : NeZero q := ⟨hp.ne'⟩
  have hl := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hp)
  rcases lt_or_ge k 100000 with hk|hk
  · apply (small_mesh hz hk).trans
    have hn : 0 ≤ Mesh.mass k := by unfold Mesh.mass; positivity
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith : (10:ℝ)^12 ≤ B+10^12+2*log q)
        (Nat.cast_nonneg _))) (pow_nonneg hn _)
  have hk' : 0 < k := by omega
  have hm := mass_pos hk'
  apply le_trans (b := total ζ q k +
    average ζ q (fun z : Cell k → ℂ ↦ exp (-40 * (k:ℝ)^2) * damping z))
  · rw [total,average,average,average,← add_div,← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun f _ ↦ lifted_split (fun e ↦
      by simp [phase,hz.norm'_eq_one hp.ne'])) (by positivity)
  apply (add_le_add (ht k q hk' hq ζ hz) (tail_mesh hz hk (by nlinarith))).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : exp (2*log q*k) ≤ exp (allowance B q k) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (Nat.cast_nonneg _))
  apply (add_le_add le_rfl h).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,allowance,allowance]
  linarith [show (1:ℝ) ≤ k by exact_mod_cast hk']

end
end
end Sudoku.Pinning
