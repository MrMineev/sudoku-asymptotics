module

public import Sudoku.OrbitDimension
public import Sudoku.SpectralOrbit
import Mathlib.Tactic.FieldSimp

/-! # Subexponential cost of the sparse-word channels -/

namespace Sudoku.Compression
@[expose] public section
open Finset Real Filter Module
noncomputable section

theorem sparse_choose {δ : ℝ} (hd : 0 < δ) {b n : ℕ}
    (hb : (b:ℝ) ≤ δ^2 * n) :
    ((b+n).choose b : ℝ) ≤ exp (2*δ*n) := by
  rw [Nat.choose_symm_add]
  apply (Matching.choose_cost hd b n).trans
  have ht : 1+1/δ ≤ exp (1/δ) := by rw [add_comm]; exact add_one_le_exp _
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht b)
    (by positivity)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  have he : (b:ℝ) * (1/δ) ≤ δ*n := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hd]
    exact hb.trans_eq (by ring)
  linarith

theorem cost_small {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ ε * (m:ℝ)^2 →
      (cost m (4*m.sqrt) s : ℝ) ≤ exp (η * (m:ℝ)^2) := by
  let δ := η/4
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ^2,by positivity,?_⟩
  obtain ⟨k,hk⟩ := exists_nat_ge (4/δ^2)
  filter_upwards [eventually_ge_atTop (k*k)] with m hm s hs
  have hr : (4:ℝ) ≤ m.sqrt * δ^2 :=
    (div_le_iff₀ (by positivity)).mp (hk.trans (Nat.cast_le.mpr (Nat.le_sqrt.mpr hm)))
  have hb : ((m*(4*m.sqrt):ℕ):ℝ) ≤ δ^2 * ((m^2:ℕ):ℝ) := by
    have he : (m.sqrt:ℝ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
    push_cast
    calc
      _ ≤ m * ((m.sqrt * δ^2) * m.sqrt) := by gcongr
      _ = δ^2 * m * (m.sqrt:ℝ)^2 := by ring
      _ ≤ δ^2 * m * m := by gcongr
      _ = _ := by ring
  rw [cost,Nat.cast_mul,Nat.add_comm (m^2) s]
  apply (mul_le_mul (sparse_choose hd hb) (sparse_choose hd (n := m^2) (by
    simpa using hs : (s:ℝ) ≤ δ^2 * ((m^2:ℕ):ℝ))) (by positivity) (by positivity)).trans
  rw [← exp_add,Nat.cast_pow]
  unfold δ
  exact le_of_eq (by congr 1; ring)

end
end
end Sudoku.Compression
