module

public import Sudoku.BestMinor
import Mathlib.Algebra.Order.Chebyshev

/-! # Extending a gauge and retaining large row sums on the selected minor -/

namespace Sudoku.Pinning
@[expose] public section
open Finset Real Network Mesh Masking
open scoped Classical
noncomputable section
variable {m k : ℕ} {H : Finset (Fin m)} {z : Cell m → ℂ}
  {u v : Fin k ↪ Fin m} {D : ℝ}

theorem extend_line (u : Fin k ↪ Fin m) (a : Fin k → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    ∃ b : Fin m → ℂ, (∀ i, ‖b i‖ = 1) ∧ ∀ i, b (u i) = a i := by
  refine ⟨Function.extend u a (fun _ ↦ 1),?_,u.injective.extend_apply a _⟩
  intro i
  unfold Function.extend
  split
  · exact ha _
  exact norm_one

theorem extend_deviation (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hs : deviation (block z u v) ≤ D) :
    deviation z ≤ D + 8 * ((m-k:ℕ):ℝ) := by
  have hk : k ≤ m := by simpa using Fintype.card_le_of_injective _ u.injective
  have hd : 0 ≤ D := le_trans (by unfold deviation; positivity) hs
  have he : ∑ i, ∑ j, ‖z (u i,v j) - 1‖^2 ≤ D * k := by
    rcases k with _|k
    · simp
    exact (div_le_iff₀ (by positivity)).mp hs
  have hf (i j) : ‖z (i,j)-1‖^2 ≤ 4 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    norm_num [hz]
  have hc (i) : ∑ j ∈ (univ.map v)ᶜ, ‖z (u i,j)-1‖^2 ≤ ((m-k:ℕ):ℝ)*4 := by
    simpa [card_compl,nsmul_eq_mul] using
      sum_le_card_nsmul (univ.map v)ᶜ (fun j ↦ ‖z (u i,j)-1‖^2) 4 (fun j _ ↦ hf _ _)
  have hr : ∑ i ∈ (univ.map u)ᶜ, ∑ j, ‖z (i,j)-1‖^2 ≤ ((m-k:ℕ):ℝ)*(m*4) := by
    apply (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hf i j).trans_eq
    simp [card_compl]
  rw [deviation,div_le_iff₀ (by positivity),← sum_add_sum_compl (univ.map u),sum_map]
  conv_lhs =>
    lhs
    arg 2
    ext i
    rw [← sum_add_sum_compl (univ.map v),sum_map]
  rw [sum_add_distrib]
  have ht := sum_le_sum (s := univ) fun i _ ↦ hc i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_left hkm hd,
    mul_le_mul_of_nonneg_right hkm (Nat.cast_nonneg (α := ℝ) (m-k))]

private theorem reference {w : Cell k → ℂ} (hk : 0 < k)
    (hd : deviation w ≤ k / 16) :
    ∃ i, ∑ j, ‖w (i,j) - 1‖ ≤ k / 4 := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (rowError w) ⟨⟨0,hk⟩,mem_univ _⟩
  have he := sum_le_sum (s := univ) fun l hl ↦ hi l hl
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have h : ∑ i, rowError w i ≤ (k:ℝ) / 16 * k := (div_le_iff₀ (by positivity)).mp hd
  refine ⟨i,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  apply (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j ↦ ‖w (i,j)-1‖)).trans
  rw [card_univ,Fintype.card_fin]
  exact (he.trans h).trans_eq (by ring)

theorem Best.row_sum (s : Best H z u v) (hz : ∀ e, ‖z e‖ = 1)
    (hk : 0 < k) (hkm : 4*m ≤ 5*k) (hd : deviation (block z u v) ≤ k / 16) (i : Fin k) :
    m / 10 ≤ ‖∑ j, z (u i,j)‖ := by
  obtain ⟨l,hl⟩ := reference hk hd
  obtain ⟨a,ha,he⟩ := s.aligned hz hk i l
  have hb : ‖(∑ j, z (u i,v j)) * a - (k:ℂ)‖ ≤ k * (1/8:ℝ) + k / 4 := by
    have ho : (k:ℂ) = ∑ _i : Fin k, (1:ℂ) := by simp
    rw [sum_mul,ho,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (add_le_add he hl)
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hn := norm_sub_norm_le (k:ℂ) ((∑ j, z (u i,v j))*a)
  rw [Complex.norm_natCast,norm_mul,ha,mul_one,norm_sub_rev] at hn
  have hr : ‖∑ j ∈ (univ.map v)ᶜ, z (u i,j)‖ ≤ ((m-k:ℕ):ℝ) := by
    apply (norm_sum_le _ _).trans_eq
    simp [hz,card_compl]
  have ht := norm_sub_norm_le (∑ j, z (u i,v j)) (∑ j, z (u i,j))
  conv_rhs at ht =>
    rw [← sum_add_sum_compl (univ.map v) (fun j ↦ z (u i,j)),sum_map,sub_add_cancel_left,norm_neg]
  have h : k ≤ m := by simpa using Fintype.card_le_of_injective _ u.injective
  rw [Nat.cast_sub h] at hr
  linarith [show 4*(m:ℝ) ≤ 5*k by exact_mod_cast hkm]

end
end
end Sudoku.Pinning
