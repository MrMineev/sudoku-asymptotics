module

public import Sudoku.MaskScales

/-! # Exponential rates for the energy on each level at a fixed frequency -/

namespace Sudoku.Network.Masking
@[expose] public section
open Real Finset
open scoped Classical
noncomputable section
variable {m A : ℕ} {δ b c : ℝ} {z : Cell m → ℂ}

def cost (δ D : ℝ) := letterCost δ ^ 2 * exp 1 * exp 4 * rowScale * columnScale δ D

def boost (m A : ℕ) := √(√((A : ℝ)/m))

theorem boost_pos (hm : 0 < m) (ha : 0 < A) : 0 < boost m A := by unfold boost; positivity

theorem scaled_series (hm : 0 < m) (hδ : 0 < δ) (z : Cell m → ℂ)
    (hb : b = 1 ∨ b = boost m A) (hc : 0 ≤ c) (hc' : c ≤ 1) (hs : c^2 * m^2 ≤ (A : ℝ)) :
    series (m^2) (rows m) (√A * b / rowScale) ^ m *
      series m (columns δ z) (c / columnScale δ (deviation z)) ^ (m^2) ≤ exp 4 ^ A := by
  have hr := row_series hm (show 0 ≤ (A : ℝ)/m by positivity) hb
  rw [sqrt_div (by positivity),← mul_assoc,mul_div_cancel₀ _ (by positivity : √m ≠ 0)] at hr
  have ht := column_series hδ z (sq_nonneg c) (pow_le_one₀ hc hc')
  rw [sqrt_sq hc] at ht
  have hp := columnScale_pos hδ z
  apply (mul_le_mul (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦
    term_nn (rows_nn m) (div_nonneg (mul_nonneg (sqrt_nonneg _) (by
      rcases hb with rfl | rfl
      · exact zero_le_one
      · unfold boost; positivity)) rowScale_pos.le) _) hr m)
    (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ term_nn (columns_nn hδ z) (by positivity) _) ht (m^2))
    (pow_nonneg (sum_nonneg fun _ _ ↦ term_nn (columns_nn hδ z) (by positivity) _) _)
    (by positivity)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_pow,
    mul_left_comm (m : ℝ) 2,mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
  linarith

theorem rate (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (ha : 0 < A) (hb : b = 1 ∨ b = boost m A) (hc : 0 < c) (hc' : c ≤ 1)
    (hs : c^2 * m^2 ≤ (A : ℝ)) :
    energy z A ≤ base z * (cost δ (deviation z) * √A / (m * b * c))^A := by
  have hm' : 0 < m := by omega
  have hb' : 0 < b := hb.elim (fun h ↦ h.symm ▸ one_pos) (fun h ↦ h.symm ▸ boost_pos hm' ha)
  have hr := rowScale_pos
  have ht := columnScale_pos hδ z
  let u := √A * b / rowScale
  let v := c / columnScale δ (deviation z)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos hu hv) A)
  apply (level_bound hm hz hδ h₁ hp hu.le hv.le A).trans
  have hf : (A.factorial : ℝ) ≤ (A : ℝ)^A := by exact_mod_cast Nat.factorial_le_pow A
  apply (mul_le_mul_of_nonneg_left (scaled_series hm' hδ z hb hc.le hc' hs)
    (by unfold base price; positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
    (by unfold base price; positivity)) (by positivity)).trans
  have he : price m δ * A * exp 4 = u*v * (cost δ (deviation z) * √A / (m * b * c)) := by
    unfold u v cost price
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [mul_assoc (base z),mul_assoc (base z),← mul_pow,← mul_pow,he,mul_pow]
  exact le_of_eq (by ring)

theorem sparse (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (ha : 0 < A) (hA : A ≤ m^2) (hb : b = 1 ∨ b = boost m A) :
    energy z A ≤ base z * (cost δ (deviation z) / b)^A := by
  have hm' : 0 < m := by omega
  have hc : √A / (m : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hA⟩
  have hs : (√A / (m : ℝ))^2 * (m : ℝ)^2 ≤ A := by
    rw [div_pow,div_mul_cancel₀ _ (by positivity),sq_sqrt (by positivity)]
  apply (rate hm hz hδ h₁ hp ha hb (by positivity) hc hs).trans
  exact le_of_eq (by congr 2; field_simp)

theorem dense (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (hA : m^2 ≤ A) :
    energy z A ≤ base z * (cost δ (deviation z) * boost m A / √m)^A := by
  have hm' : 0 < m := by omega
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hb := boost_pos hm' ha
  have hs : (1:ℝ)^2 * (m:ℝ)^2 ≤ A := by rw [one_pow,one_mul]; exact_mod_cast hA
  apply (rate hm hz hδ h₁ hp ha (Or.inr rfl) one_pos le_rfl hs).trans
  have he : boost m A ^ 2 = √A / √m := by
    rw [boost,sq_sqrt (by positivity),sqrt_div (by positivity)]
  apply le_of_eq
  congr 2
  rw [mul_one,div_eq_div_iff (by positivity) (by positivity)]
  rw [← (eq_div_iff (by positivity : √m ≠ 0)).mp he]
  linear_combination cost δ (deviation z) * boost m A ^ 2 *
    sq_sqrt (show 0 ≤ (m : ℝ) by positivity)

theorem cost_nn (hδ : 0 < δ) (z : Cell m → ℂ) : 0 ≤ cost δ (deviation z) := by
  have := columnScale_pos hδ z
  have := rowScale_pos
  unfold cost
  positivity

theorem window (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (ha : 0 < A)
    (hl : (2 * cost δ (deviation z))^4 * m ≤ A)
    (hu : (2 * cost δ (deviation z))^4 * A ≤ (m : ℝ)^3) :
    energy z A ≤ base z * (1/2)^A := by
  have hm' : 0 < m := by omega
  have hb := boost_pos hm' ha
  have he : boost m A ^ 4 = (A : ℝ)/m := fourth (by positivity)
  have hc := cost_nn hδ z
  have hn : 0 ≤ base z := sq_nonneg _
  rcases le_total A (m^2) with hA | hA
  · apply (sparse hm hz hδ h₁ hp ha hA (Or.inr rfl)).trans
    apply mul_le_mul_of_nonneg_left _ hn
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hb (by norm_num),one_mul,mul_comm]
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
    rwa [he,le_div_iff₀ (by positivity)]
  apply (dense hm hz hδ h₁ hp hA).trans
  apply mul_le_mul_of_nonneg_left _ hn
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm _ 2,← mul_assoc]
  apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow,he,← mul_div_assoc,div_le_iff₀ (by positivity),
    show (√m)^4 * m = (m : ℝ)^3 by rw [show 4 = 2*2 by rfl,pow_mul,
      sq_sqrt (by positivity),← pow_succ]]
  exact hu

theorem window_sum {L U : ℕ} (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (hl' : 0 < L) (hl : (2 * cost δ (deviation z))^4 * m ≤ L)
    (hu : (2 * cost δ (deviation z))^4 * U ≤ (m : ℝ)^3) :
    ∑ A ∈ Ico L U, energy z A ≤ base z * (2 * (1/2)^L) := by
  apply le_trans (b := ∑ A ∈ Ico L U, base z * (1/2)^A)
  · apply sum_le_sum
    intro A hA
    obtain ⟨hlA,huA⟩ := mem_Ico.mp hA
    exact window hm hz hδ h₁ hp (hl'.trans_le hlA) (hl.trans (Nat.cast_le.mpr hlA))
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr huA.le) (by positivity)).trans hu)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total L U with h | h
  · rw [sum_Ico_eq_sub _ h]
    linarith [geom_sum_mul (1/2 : ℝ) U,geom_sum_mul (1/2 : ℝ) L,show 0 ≤ (1/2 : ℝ)^U by positivity]
  rw [Ico_eq_empty_of_le h,sum_empty]
  positivity

end
end
end Sudoku.Network.Masking
