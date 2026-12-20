module

public import Sudoku.OuterTail

/-! # Absolute comparison error for insertion of low-degree observables -/

namespace Sudoku.Mesh
@[expose] public section
open Real Filter Finset
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

def floorMod (z : Cell m → ℂ) := max (modulus z) (mass m * exp (-1))

theorem floorMod_pos (hm : 0 < m) (z : Cell m → ℂ) : 0 < floorMod z :=
  lt_of_lt_of_le (mul_pos (mass_pos hm) (exp_pos _)) (le_max_right _ _)

private theorem absolute_close [NeZero q] (hz : IsPrimitiveRoot ζ q)
    (hm : 20000000000 ≤ m) (hq : 16 * m^2 ≤ q)
    (hd : 6 * (tolerance + 16 / q) ≤ (1 / 10000000000 : ℝ)^2)
    (ht : log m + 1 ≤ tilt m (radius m)) :
    average ζ q (((comparisonSet m)ᶜ ∩ {w | Close w tolerance}).indicator
      (fun w ↦ ‖integrand w‖)) ≤ mass m ^ (m^2) *
      exp ((401000000000 + 2 * log q) * m - cutoff m * tilt m (radius m)) := by
  have hm' : 0 < m := by omega
  have hp := NeZero.pos q
  have hq' : 4*m < q := by have := Nat.le_self_pow (by decide : 2 ≠ 0) m; omega
  have hr : 0 ≤ radius m := by unfold radius growth; positivity
  have hx := mass_pos hm'
  rw [average,div_le_iff₀ (by positivity)]
  apply (close_sum hz hm hq hr hd (comparisonSet m) (sparse_outliers
    (ρ := radius m) (K := cutoff m) hz)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cost_nonneg ζ q m _)
      (cost_bound hz hm hq' ht) _) (by positivity)) (exp_pos _).le) (sq_nonneg _)).trans
  have he : ((q : ℝ) ^ m) ^ 2 = exp (2 * log q * m) := by
    rw [show 2 * log q * m = 2 * ((m : ℝ) * log q) by ring,
      show (2 : ℝ) = ↑(2 : ℕ) by norm_num,exp_nat_mul,exp_nat_mul,exp_log (by positivity)]
  rw [he,mul_pow,mul_pow (mass m),← exp_nat_mul,Nat.cast_pow,
    show (4:ℝ)^m = exp (m * log 4) by rw [exp_nat_mul,exp_log (by norm_num)]]
  have hb : exp (2 * log q * m) * exp (400000000000*m - cutoff m * tilt m (radius m)) *
      exp (m * log 4) * exp ((m:ℝ)^2 * (700000001/m)) ≤
      exp ((401000000000 + 2 * log q) * m - cutoff m * tilt m (radius m)) := by
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp,
      show (m:ℝ)^2 * (700000001/m) = 700000001*m by field_simp]
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
      (Nat.cast_nonneg (α := ℝ) m)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by positivity)) (by positivity))
  exact le_of_eq (by ring)

theorem absolute_tail : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    average ζ (m^4) ((comparisonSet m)ᶜ.indicator (fun z ↦ floorMod z ^ (m^2))) ≤
      3 * (mass m ^ (m^2) * exp (-(m:ℝ) * growth m / 256)) := by
  filter_upwards [growth_large,exterior_bound,eventually_ge_atTop 20000000000]
    with m hg hf hm ζ hz
  have hm' : 0 < m := by omega
  have hp := mass_pos hm'
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hq : 16*m^2 ≤ m^4 := by
    rw [show m^4 = m^2*m^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hd : 6 * (tolerance + 16 / ((m^4:ℕ):ℝ)) ≤ (1/10000000000:ℝ)^2 := by
    have ht : (20000000000:ℝ) ≤ m := by exact_mod_cast hm
    rw [Nat.cast_pow]
    unfold tolerance
    have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 20000000000^4)
      (pow_le_pow_left₀ (by norm_num) ht 4)
    rw [show (16:ℝ) / (m:ℝ)^4 = 16 * (1 / (m:ℝ)^4) by ring]
    linarith
  have ht : log m + 1 ≤ tilt m (radius m) := by
    rw [cutoff_tilt hm']
    nlinarith [hg.1,hg.2]
  let B := mass m ^ (m^2) * exp (-(m:ℝ) * growth m / 256)
  have hc := (absolute_close hz hm hq hd ht).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (cutoff_gain hm' hg.1 hg.2)) (by positivity))
  have he : average ζ (m^4) (fun _ : Cell m → ℂ ↦ (mass m * exp (-1))^(m^2)) ≤ B := by
    rw [average,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
      show Fintype.card (Cell m) = m^2 by simp [Cell,sq],Nat.cast_pow,mul_comm,
      mul_div_cancel_right₀ _ (by positivity),mul_pow,← exp_nat_mul,Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    have hl : growth m ≤ m := (le_self_pow₀ (by linarith [hg.1] : 1 ≤ growth m)
      (by decide : 20 ≠ 0)).trans_eq (growth_pow m)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show 3*B = B+B+B by ring]
  apply le_trans _ (add_le_add (add_le_add hc (hf ζ hz)) he)
  rw [exterior,average,average,average,average,← add_div,← add_div,
    ← sum_add_distrib,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro f _
  let z := phase ζ f
  have hu (e) : ‖z e‖ = 1 := by simp [z,phase,hz.norm'_eq_one (by positivity)]
  have ha : floorMod z ^ (m^2) ≤ ‖integrand z‖ + (mass m * exp (-1)) ^ (m^2) := by
    unfold floorMod
    rcases le_total (modulus z) (mass m * exp (-1)) with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (norm_nonneg _)
    rw [max_eq_left h,modulus_pow hu]
    exact le_add_of_nonneg_right (by positivity)
  by_cases hs : z ∈ comparisonSet m <;> by_cases hl : Close z tolerance <;>
    simp [← show z = phase ζ f from rfl,hs,hl] <;>
    first | exact ha | positivity

end
end
end Sudoku.Mesh
