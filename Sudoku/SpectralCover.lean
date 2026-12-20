module

public import Sudoku.BlockCover
public import Sudoku.HighDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Star.Real

/-! # Significant eigenspaces contain vectors symmetric on almost all positions -/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Finset Module Module.End Network.Letters Real Filter
open scoped Classical
noncomputable section
variable {m n : ℕ} {V : Submodule ℝ (X m → ℝ)} {C ε r : ℝ}

theorem fourth_dimension (hr : 0 ≤ r) (he : ∀ v ∈ V, (transition m)^4 *ᵥ v = r • v) :
    finrank ℝ V * r ≤ fourthTrace m := by
  have hp : ((transition m)^4).PosSemidef := by
    have h : (transition m)^4 = ((transition m)^2)ᵀ * (transition m)^2 := by
      rw [transition_square_symm,← pow_add]
    rw [h,← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  have hsub : V ≤ eigenspace (toLin' ((transition m)^4)) r :=
    fun v hv ↦ mem_eigenspace_iff.mpr (he v hv)
  have h := (Submodule.finrank_mono hsub).trans (eigencount hp.1 r)
  rw [fourthTrace,hp.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hr).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.filter fun i ↦ r = hp.1.eigenvalues i))
    (fun i _ _ ↦ hp.eigenvalues_nonneg i))
  exact sum_le_sum fun _ hi ↦ (mem_filter.mp hi).2.le

theorem small_remainder (hc : 0 < C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      (n.factorial : ℝ) ≤ exp (C * (m:ℝ)^2) * ((m:ℝ) + m * (m.sqrt:ℝ))^n →
      (n:ℝ) < ε * (m:ℝ)^2 := by
  let A := (C+1)/ε
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge (2 * exp A * exp 1 / ε)
  filter_upwards [eventually_ge_atTop (k*k),eventually_gt_atTop 0] with m hm hm' n hn
  by_contra! he
  have hm₁ : (0:ℝ) < m := by exact_mod_cast hm'
  have hk₁ : 2 * exp A * exp 1 ≤ (m.sqrt:ℝ) * ε :=
    (div_le_iff₀ hε).mp (hk.trans (Nat.cast_le.mpr (Nat.le_sqrt.mpr hm)))
  have hs : (1:ℝ) ≤ m.sqrt := by exact_mod_cast (Nat.le_sqrt.mpr (show 1*1 ≤ m by omega))
  have hs' : (m.sqrt:ℝ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
  let d := (m:ℝ) + m * (m.sqrt:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hd' : exp A * d ≤ n / exp 1 := by
    rw [le_div_iff₀ (exp_pos _)]
    calc
      _ ≤ 2 * exp A * exp 1 * (m.sqrt:ℝ) * m := by
        unfold d
        nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ exp A * exp 1 * m by positivity)]
      _ ≤ (m.sqrt:ℝ) * ε * m.sqrt * m := by gcongr
      _ ≤ ε * (m:ℝ)^2 := by
        nlinarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ ε * m by positivity)]
      _ ≤ n := he
  have hb := (pow_le_pow_left₀ (by positivity) hd' n).trans
    ((Matching.factorial_lower n).trans hn)
  rw [mul_pow,← exp_nat_mul] at hb
  have hu := exp_le_exp.mp (le_of_mul_le_mul_right hb (pow_pos hd n))
  have ha : ε * A = C + 1 := by unfold A; field_simp
  have ht := mul_le_mul_of_nonneg_right he hA.le
  rw [mul_right_comm,ha] at ht
  nlinarith

def Covered (ε : ℝ) (v : X m → ℝ) : Prop :=
  ∃ B R, Cover univ (m * m.sqrt) B R ∧ B.card ≤ 4 * m.sqrt ∧
    (R.card : ℝ) < ε * (m:ℝ)^2 ∧ ∀ T ∈ B, SymmetricBlock T v

theorem spectral_cover (hc : 0 < C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (r : ℝ), exp (-C * (m:ℝ)^2) ≤ r →
      ∀ V : Submodule ℝ (X m → ℝ), Stable V →
      (∀ v ∈ V, (transition m)^4 *ᵥ v = r • v) →
      ∀ v ∈ V, v ≠ 0 → ∃ w ∈ V, w ≠ 0 ∧ Covered ε w := by
  filter_upwards [fourth_trace_small zero_lt_one,small_remainder (show 0 < C+1 by positivity) hε,
    eventually_gt_atTop 0] with m ht hs hm r hr V hV he v hv hn
  have hd : (finrank ℝ V : ℝ) ≤ exp ((C+1) * (m:ℝ)^2) := by
    apply le_of_mul_le_mul_right _ (exp_pos (-C * (m:ℝ)^2))
    apply (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans
    apply ((fourth_dimension ((exp_pos _).le.trans hr) he).trans ht).trans
    rw [← exp_add]
    exact le_of_eq (by congr 1; ring)
  have hi : InvariantOn univ V := fun a _ b _ w hw ↦ by
    rw [move_apply]
    exact hV w hw _
  obtain ⟨B,R,hB,hR,w,hw,hnw,hf⟩ := block_cover hi (m*m.sqrt) hv hn
  refine ⟨w,hw,hnw,B,R,hB,?_,hs R.card ?_,hf⟩
  · have ht := hB.count
    rw [card_univ,Fintype.card_fin] at ht
    have hb : B.card * m.sqrt ≤ m := by
      apply Nat.le_of_mul_le_mul_right _ hm
      rw [mul_assoc,mul_comm m.sqrt m,← sq]
      exact (Nat.le_add_right _ _).trans ht
    have h₁ : 1 ≤ m.sqrt := Nat.le_sqrt.mpr (by omega)
    apply Nat.le_of_mul_le_mul_right _ h₁
    nlinarith [Nat.sqrt_le_add m]
  rw [Nat.cast_mul] at hR
  exact hR.trans (mul_le_mul_of_nonneg_right hd (by positivity))

end
end
end Sudoku.SymbolAction
