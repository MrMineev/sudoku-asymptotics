module

public import Sudoku.PinMask

/-! # Sparse rows and the cost of crossing the row threshold -/

namespace Sudoku.Pinning
@[expose] public section
open Network Masking Letters Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {η : ℝ} {p : Mask m}

def cutoff (η : ℝ) := (rebate * η)^4 / (3 * exp 1 ^ 2)^2

def frequent (η : ℝ) (p : Mask m) :=
  univ.filter fun i ↦ cutoff η * (m:ℝ)^2 ≤ (p i).card

def tilt (η : ℝ) (J : Finset (Fin m)) (i : Fin m) :=
  if i ∈ J then exp 1 else η

theorem cutoff_pos (hη : 0 < η) : 0 < cutoff η := by
  have := rebate_pos
  unfold cutoff
  positivity

theorem tilt_bounds (hη : 0 < η) (hu : η ≤ 1) (J : Finset (Fin m)) (i : Fin m) :
    0 ≤ tilt η J i ∧ tilt η J i ≤ 3 := by
  unfold tilt
  split
  · exact ⟨(exp_pos _).le,by linarith [exp_one_lt_d9]⟩
  exact ⟨hη.le,by linarith⟩

theorem tilt_mass (hη : 0 < η) (J : Finset (Fin m)) :
    ∑ i, tilt η J i ≤ η * m + 3 * J.card := by
  have h (i : Fin m) : tilt η J i ≤ η + if i ∈ J then 3 else 0 := by
    unfold tilt
    split <;> linarith [exp_one_lt_d9]
  apply (sum_le_sum fun i _ ↦ h i).trans_eq
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  ring

private theorem base_bound (hm : 0 < m) {t : ℕ} {a : ℝ} (ha : 0 < a)
    (ht : (3 * exp 1 ^ 2)^2 * t ≤ a^4 * (m:ℝ)^2) :
    rowWeight m t ≤ a^t := by
  apply pow_le_pow_left₀ (sqrt_nonneg _)
  rw [sqrt_le_left ha.le,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),mul_pow (a^2),← pow_mul a]
  exact ht

theorem tilted_rows (hm : 0 < m) (hη : 0 < η) (hp : limited p) :
    ∏ i, rowWeight m (p i).card ≤
      exp (-(frequent η p).card * (cutoff η * (m:ℝ)^2)) *
        ∏ i, (rebate * tilt η (frequent η p) i)^(p i).card := by
  have he : exp (-(frequent η p).card * (cutoff η * (m:ℝ)^2)) =
      ∏ i : Fin m, if i ∈ frequent η p then exp (-(cutoff η * (m:ℝ)^2)) else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,← exp_nat_mul]
    congr 1
    ring
  rw [he,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ ↦ by unfold rowWeight; positivity)
  intro i _
  have hr := rebate_pos
  unfold tilt
  split
  · rename_i hi
    have ht := (mem_filter.mp hi).2
    have hs := (mul_le_mul_of_nonneg_right
      (le_max_right _ ((3 * exp 1 ^ 2 / rebate^2)^2)) (by positivity)).trans (hp i)
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),← pow_mul,mul_comm _ (rebate ^ _)] at hs
    apply (base_bound hm hr hs).trans
    rw [mul_pow,← exp_nat_mul,mul_left_comm,← exp_add]
    exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by linarith))
  rename_i hi
  rw [one_mul]
  apply base_bound hm (mul_pos hr hη)
  have ht := le_of_not_ge (show ¬cutoff η * (m:ℝ)^2 ≤ (p i).card from
    fun h ↦ hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  rwa [cutoff,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm ((p i).card : ℝ)] at ht

end
end
end Sudoku.Pinning
