module

public import Sudoku.PinResidual
public import Sudoku.MinorAverage

/-! # Paying for the residual rows with the maximizing minor's deletion penalty -/

namespace Sudoku.Pinning
@[expose] public section
open Finset Real Network Mesh Masking
open Compression (volume volume_pos)
open scoped Classical
noncomputable section
variable {m k : ℕ} {H : Finset (Fin m)} {z : Cell m → ℂ} {u v : Fin k ↪ Fin m}
  {η : ℝ}

def radius (η : ℝ) := min (1/100) (cutoff η)

theorem radius_pos (hη : 0 < η) : 0 < radius η :=
  lt_min (by norm_num) (cutoff_pos hη)

private theorem sparse_cost {b d D : ℝ} (hη : 0 < η) (hu : η ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    (η * (512 * D + 10 * (b + d + 1)) + 3*d) / 10^10 ≤
      η * (b+1) + d/4096 + excess D := by
  unfold excess
  split <;> nlinarith [mul_nonneg hη.le hb,mul_nonneg hη.le hd]

private theorem dense_cost {b d D : ℝ} (hη : 0 < η) (hb : 0 ≤ b) (_hd : 0 ≤ d)
    (ht : 20 * (b + 1) + 50000 ≤ 512 * D + 10 * (b + d + 1)) :
    (512 * D + 10 * (b + d + 1) + 3 * (512 * D + 10 * (b + d + 1))) / 10^10 ≤
      η * (b+1) + d/4096 + excess D := by
  unfold excess
  split <;> linarith [mul_nonneg hη.le hb]

def toll (η : ℝ) (b d : ℕ) (D : ℝ) := η * (b+1) + d/4096 + excess D

theorem Best.frequency (hm : 0 < m) (hh : 2*H.card ≤ m) (s : Best H z u v)
    (hz : ∀ e, ‖z e‖ = 1) (hη : 0 < η) (hu : η ≤ 1)
    (hb : 20 * ((H.card:ℝ)+1) + 50000 ≤ radius η * m) :
    ∃ c : Centres m, ∀ y : Labels m,
      joint (allowed H) (spectrum (weight H y) z c) ≤
        volume m ^ H.card * ((m-H.card).factorial * score H z u v)^(m^2) *
          exp (m + toll η H.card (m-H.card-k) (decay (block z u v)) * (m:ℝ)^2) := by
  obtain ⟨a,b,ha,hb',hd⟩ := block_gauge hz u v
  let w := Sudoku.rescale z a b
  have hw (e) : ‖w e‖ = 1 := by simp [w,Sudoku.rescale,hz,ha,hb']
  have sw : Best H w u v := s.rescale ha hb'
  have he : score H w u v = score H z u v := by
    have he' : block w u v = Sudoku.rescale (block z u v) (a ∘ u) (b ∘ v) := rfl
    simp [score,he',modulus,permanent_rescale,norm_prod,Function.comp,ha,hb']
  let d := m-H.card-k
  let D := decay (block z u v)
  let V := 512 * D + 10 * (H.card + (d:ℝ) + 1)
  have hk := s.size
  have heq : ((m-k:ℕ):ℝ) = H.card + (d:ℝ) := by
    exact_mod_cast (show m-k = H.card + d by unfold d; omega)
  have heq' : (m:ℝ) = k + ((H.card:ℝ) + d) := by
    exact_mod_cast (show m = k + (H.card + d) by unfold d; omega)
  have hn : 0 ≤ D := decay_nn _
  have hm' := Nat.cast_pos (α := ℝ) |>.mpr hm
  have hd' : deviation (block w u v) ≤ 512 * D + 1 := hd
  have hv : reserve w (1+H.card) ≤ V := by
    have hh' := extend_deviation hm hw hd'
    rw [heq] at hh'
    unfold reserve V
    push_cast
    linarith
  have hp := volume_pos m
  have hs : 0 < score H z u v := mul_pos (exp_pos _) s.pos
  by_cases h : V ≤ radius η * m
  · have ht := h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm'.le)
    unfold V at ht
    have hkm : 4*m ≤ 5*k := by
      exact_mod_cast (show 4*(m:ℝ) ≤ 5*k by linarith)
    have hsmall : deviation (block w u v) ≤ k / 16 := by linarith
    have hc := exact_estimate hm hh sw hw (by omega) hkm hsmall
    refine ⟨exactOn u w,fun y ↦ ?_⟩
    rw [← spectrum_rescale z ha hb']
    have ht' := pin_joint hm hc hη hu (deleted_sum sw).le hv
      (h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm'.le)) y
    rw [he] at ht'
    apply ht'.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sparse_cost hη hu (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn) (sq_nonneg _))
  refine ⟨linearCentre w,fun y ↦ ?_⟩
  rw [← spectrum_rescale z ha hb']
  have hr : ∑ i, unpaid H (rowError w) i ≤ V * m := by
    apply le_trans (b := ∑ i, rowError w i)
    · apply sum_le_sum
      intro i _
      unfold unpaid
      split
      · exact rowError_nn _ _
      exact le_rfl
    apply (div_le_iff₀ hm').mp
    change deviation w ≤ V
    unfold reserve at hv
    linarith [Nat.cast_nonneg (α := ℝ) (1+H.card)]
  have ht := coarse_joint hm (linear_estimate hm hh sw hw) hr hv y
  rw [he] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  exact le_add_of_nonneg_of_le hm'.le (mul_le_mul_of_nonneg_right
    (dense_cost hη (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hb.trans (le_of_not_ge h)))
    (sq_nonneg _))

end
end
end Sudoku.Pinning
