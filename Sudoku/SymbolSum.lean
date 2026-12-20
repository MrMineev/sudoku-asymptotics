module

public import Sudoku.LinearEnergy

/-! # Summing the row-dependent errors independently for each symbol -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Real Letters
open scoped Classical
noncomputable section
variable {m : ℕ}

def fee (z : Cell m → ℂ) (n : ℕ) (i : Fin m) :=
  (reserve z n + rowError z i) / (4096 * m)

def charge (z : Cell m → ℂ) (I : Finset (Fin m)) := ∏ i ∈ I, fee z I.card i

theorem fee_nn (z : Cell m → ℂ) (n i) : 0 ≤ fee z n i :=
  div_nonneg (add_nonneg (reserve_pos z n).le (rowError_nn z i)) (by positivity)

theorem charge_nn (z : Cell m → ℂ) (I) : 0 ≤ charge z I :=
  prod_nonneg fun _ _ ↦ fee_nn _ _ _

theorem four_sum (hm : 0 < m) (z : Cell m → ℂ) (n : ℕ) :
    ∑ i, 4 * fee z n i = (n + 1 + 2 * deviation z) / 1024 := by
  simp only [fee,← mul_sum,← sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,reserve,deviation,rowError]
  field_simp
  ring

theorem charge_level (hm : 0 < m) (z : Cell m → ℂ) (n : ℕ) :
    ∑ I ∈ univ.filter (fun I : Finset (Fin m) ↦ I.card = n), charge z I ≤
      exp ((1 + 2 * deviation z) / 1024) * (1/2)^n := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^n)
  apply le_trans (b := ∏ i, (1 + 4 * fee z n i))
  · rw [prod_one_add,mul_sum]
    have hsub : univ.filter (fun I : Finset (Fin m) ↦ I.card = n) ⊆ univ.powerset :=
      fun I _ ↦ mem_powerset.mpr (subset_univ I)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
      (fun I _ _ ↦ prod_nonneg fun i _ ↦ mul_nonneg (by norm_num) (fee_nn z n i)))
    apply sum_le_sum
    intro I hi
    rw [prod_mul_distrib,prod_const,charge,(mem_filter.mp hi).2]
  apply (prod_le_prod₀ (fun i _ ↦ add_nonneg zero_le_one
    (mul_nonneg (by norm_num) (fee_nn z n i)))
    (fun i _ ↦ show 1 + 4 * fee z n i ≤ exp (4 * fee z n i) by
      linarith [add_one_le_exp (4 * fee z n i)])).trans
  rw [← exp_sum,four_sum hm,show ((n:ℝ)+1+2*deviation z)/1024 =
    (1+2*deviation z)/1024+n*(1/1024) by ring,exp_add,exp_nat_mul,
    mul_left_comm ((4:ℝ)^n),← mul_pow,show (4:ℝ)*(1/2) = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le
    (by rw [← le_log_iff_exp_le (by norm_num)]; linarith [log_two_gt_d9]) _) (exp_pos _).le

theorem charge_sum (hm : 0 < m) (z : Cell m → ℂ) :
    ∑ I : Finset (Fin m), charge z I ≤ exp (2 + deviation z / 512) := by
  have h (I : Finset (Fin m)) (_ : I ∈ univ) : I.card ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using I.card_le_univ))
  rw [← sum_fiberwise_of_maps_to h]
  apply (sum_le_sum fun n _ ↦ charge_level hm z n).trans
  rw [← mul_sum]
  have hs : ∑ n ∈ range (m+1), (1/2:ℝ)^n ≤ exp 1 := by
    linarith [geom_sum_mul (1/2 : ℝ) (m+1),show 0 ≤ (1/2:ℝ)^(m+1) by positivity,
      add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

theorem charge_masks (hm : 0 < m) (z : Cell m → ℂ) :
    ∑ p : Mask m, ∏ s, charge z (active p s) ≤ exp (2 + deviation z / 512)^(m^2) := by
  let e : Mask m ≃ (Symbol m → Finset (Fin m)) :=
    { toFun := active
      invFun := fun f i ↦ univ.filter fun s ↦ i ∈ f s
      left_inv := by intro p; ext; simp [active]
      right_inv := by intro f; ext; simp [active] }
  rw [show (∑ p : Mask m, ∏ s, charge z (active p s)) =
    ∏ _s : Symbol m, ∑ I : Finset (Fin m), charge z I by
      rw [Fintype.prod_sum]
      exact e.sum_comp (fun f ↦ ∏ s, charge z (f s)),
    prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ charge_nn z _) (charge_sum hm z) _

end
end
end Sudoku.Network.Masking
