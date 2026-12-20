module

public import Sudoku.ThinFourier
public import Sudoku.MeshLoss

/-! # Subexponential norm of the transformed skeleton on the cubic scale -/

namespace Sudoku.Compression
@[expose] public section
open Real Finset Mesh Filter
open scoped Classical
noncomputable section
variable {η : ℝ}

theorem balance_cost (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, (m.factorial:ℝ)^(m^2) ≤
      skeletonCount m * exp (η * (m:ℝ)^3) := by
  filter_upwards [count_loss,log_small (show 0 < η/2 by positivity),
    eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (6/η))] with m hc hl hm hh
  have hp : 0 < m := by omega
  have ht : (m.factorial:ℝ) ≤ m.factorial * Mesh.mass m * (3*m) := by
    rw [mul_assoc,mul_comm (Mesh.mass m)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (mass_lower hp)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) ht (m^2)).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right ((mass_skeleton hm).trans hc) (by positivity :
    0 ≤ (3*(m:ℝ))^(m^2))).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← exp_log (by positivity : (0:ℝ) < 3*m),← exp_nat_mul,← exp_add,exp_le_exp,
    log_mul (by norm_num) (by positivity),Nat.cast_pow]
  have h₁ : 6 ≤ (m:ℝ) * η := (div_le_iff₀ hη).mp hh
  have h₂ : 1 ≤ (m:ℝ) := by exact_mod_cast hp
  have h₃ : log 3 ≤ (2:ℝ) := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  nlinarith [mul_le_mul_of_nonneg_right (show log 3 + log m + 1 ≤ η*m by linarith)
    (sq_nonneg (m:ℝ))]

theorem thin_skeleton (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in atTop, ∀ A : Maps m, (∀ i, Thin γ (A i)) →
      (Fintype.card (X m):ℝ)^m * lengthSq (onSkeleton fun i ↦ tensor (A i)) ≤
        (skeletonCount m:ℝ)^2 * exp (η * (m:ℝ)^3) := by
  obtain ⟨γ,hγ,h⟩ := thin_permutation (half_pos hη)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [balance_cost (show 0 < η/4 by positivity),eventually_gt_atTop 0]
    with m hc hm A ha
  have hz := Complex.isPrimitiveRoot_exp (m^2+1) (by omega)
  have ht := skeleton_length hz (Nat.lt_succ_self _) ha _ _ (by positivity :
    (0:ℝ) ≤ (m:ℝ)^m) (h hm)
  have hw : (Fintype.card (X m):ℝ)^m ≤ ((m:ℝ)^m)^(m^2) := by
    rw [pow_right_comm (m:ℝ)]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast (show Fintype.card (X m) ≤ m^(m^2) by
      simpa [Word,Symbol] using Fintype.card_subtype_le (Balanced (m := m)))
  apply ((mul_le_mul_of_nonneg_right hw (show 0 ≤ lengthSq (onSkeleton fun i ↦ tensor (A i))
    from sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ht).trans
  rw [mul_pow,pow_right_comm (m.factorial:ℝ) 2]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
    (by positivity)).trans
  rw [mul_pow,mul_assoc,← exp_nat_mul,← exp_nat_mul,← exp_add]
  push_cast
  exact le_of_eq (by congr 2; ring)

end
end
end Sudoku.Compression
