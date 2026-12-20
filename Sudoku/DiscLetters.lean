module

public import Sudoku.DiscMinor
public import Sudoku.FrozenRatio

/-! # Marked columns on the exceptional-cell polydisc -/

namespace Sudoku.Network
@[expose] public section
open Finset Real Mesh AnalyticWeights Metric
noncomputable section
variable {m : ℕ} {z u : Cell m → ℂ} {F : Finset (Cell m)}

theorem near_freeze (hm : 2 ≤ m) (hg : 10^16 ≤ growth m)
    (hf : F.card < cutoff m) (hu : ∀ e, ‖u e‖ = 1) (hz : inside 1 (radius m) z) :
    NearDisc (freeze F u z) := by
  have hr : 0 < radius m := by unfold radius growth; positivity
  have ht := enlarged_cutoff hg hf
  have hn (e) (he : e ∉ F) : ‖freeze F u z e - 1‖ ≤ 64*radius m := by
    simpa [freeze,he,dist_eq_norm_sub] using (mem_ball.mp (hz e)).le
  have hb := lineBound_exceptions (by omega : 0 < m) (by positivity) F hn
    (fun e he ↦ by simp [freeze,he,hu]; norm_num)
  have hc : (m:ℝ) * (64*radius m + 3*F.card/m) ≤ m/128/32 := by
    have := mul_le_mul_of_nonneg_left (show 64*radius m + 3*F.card/m ≤ 1/4096 by
      linarith) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  refine ⟨hm,?_,fun i ↦ (hb.2 i).trans hc,fun j ↦ (hb.1 j).trans hc⟩
  intro e
  by_cases he : e ∈ F
  · simp [freeze,he,hu]
  have hs := norm_sub_norm_le (freeze F u z e) 1
  rw [norm_one] at hs
  linarith [hn e he,show 0 ≤ 3 * (F.card:ℝ) / m by positivity]

theorem deviation_freeze (hm : 0 < m) (hg : 10^16 ≤ growth m)
    (hf : F.card < cutoff m) (hu : ∀ e, ‖u e‖ = 1) (hz : inside 1 (radius m) z) :
    deviation (freeze F u z) ≤ 4100 * growth m ^ 2 := by
  have hp : 0 < growth m := by linarith
  have hk : (F.card : ℝ) ≤ growth m ^ 19 :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hf)).trans (Nat.floor_le (by positivity))
  have he (e) : ‖freeze F u z e - 1‖^2 ≤ (64*radius m)^2 + if e ∈ F then 4 else 0 := by
    by_cases h : e ∈ F
    · rw [ite_eq_left h,freeze,ite_eq_left h]
      have ht := norm_sub_le (u e) 1
      rw [hu,norm_one] at ht
      nlinarith [norm_nonneg (u e - 1),sq_nonneg (64 * radius m)]
    rw [ite_eq_right h,add_zero,freeze,ite_eq_right h]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm_sub] using
      (mem_ball.mp (hz e)).le) 2
  rw [deviation,div_le_iff₀ (by positivity),← Fintype.sum_prod_type']
  apply (sum_le_sum fun e _ ↦ he e).trans
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,show Fintype.card (Cell m) = m^2 by simp [Cell,sq],
    Nat.cast_pow,radius,← growth_pow]
  have ht : growth m ^ 19 ≤ growth m ^ 22 := pow_le_pow_right₀ (by linarith) (by decide)
  have hx : (growth m ^ 20)^2 * (64 * (1/growth m^9))^2 = 4096 * growth m^22 := by
    field_simp
    norm_num
  rw [hx]
  linarith

namespace NearDisc

def cost : ℝ := 1024 * Plan.constant 1024

def free (z : Cell m → ℂ) := letterWeight (1/32768) 1024 z

theorem free_squares (hm : 0 < m) (hg : 10^16 ≤ growth m)
    (hf : F.card < cutoff m) (hu : ∀ e, ‖u e‖ = 1) (hz : inside 1 (radius m) z)
    (a : ℕ) : (a:ℝ) + ∑ y, (free (freeze F u z) a y)^2 ≤
      10^18 * (a + growth m ^ 2) := by
  have h := weight_squares hm (by norm_num : (0:ℝ) < 1024) (1/32768) (freeze F u z) a
  unfold letterBudget at h
  unfold free
  linarith [deviation_freeze hm hg hf hu hz, Nat.cast_nonneg (α := ℝ) a, sq_nonneg (growth m)]

theorem change (h : NearDisc z) (I : Finset (Fin m)) (v : Fin m → Fin m) :
    Replaces (permMatrix z) (markedMatrix z (marginal z) I v) I 1024 := by
  constructor
  · intro j hj i
    simp [markedMatrix,permMatrix,hj]
  intro j hj
  simp only [markedMatrix,Matrix.of_apply,ite_eq_left hj,norm_mul]
  apply (sum_le_sum fun i _ ↦ mul_le_mul (h.entry (j,i)) (norm_sub_le _ _)
    (norm_nonneg _) (by norm_num)).trans
  rw [← mul_sum]
  simp only [sum_add_distrib,apply_ite norm,norm_one,norm_zero,sum_ite_eq',
    mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith [h.centre j (v j)]

theorem factor (h : NearDisc z) (a : ℕ) (j y : Fin m) :
    letterFactor 1024 z (marginal z) a j y ≤ free z a y := by
  unfold letterFactor free letterWeight
  apply le_trans (add_le_add_left (add_le_add_right (h.residual_bound j y) _) _)
  rw [div_pow,div_div_eq_mul_div _ ((m : ℝ)^2)]
  exact le_of_eq (by ring)

theorem letters (h : NearDisc z) (I : Finset (Fin m)) (v : Fin m → Fin m) :
    ‖(markedMatrix z (marginal z) I v).permanent / (permMatrix z).permanent‖ ≤
      (cost / m)^I.card * soloProduct (free z I.card) I v := by
  have hm : 0 < m := lt_of_lt_of_le (by decide) h.dim
  let w : ℝ := m/1024
  have hw : 0 < w := by unfold w; positivity
  have he := (envelope_mono hw.le (show w ≤ (m:ℝ)/128 by
    unfold w; linarith [Nat.cast_nonneg (α := ℝ) m]) (permMatrix z)).trans_eq h.top
  have hk : 1024 ≤ Plan.constant 1024 := by norm_num [Plan.constant]
  have hp : 0 < Plan.constant 1024 := by linarith
  have hb := h.change I v
  have hq : cost / m = Plan.constant 1024 / w := by unfold cost w; field_simp
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr h.nonzero),mul_comm _ ‖_‖,← mul_assoc,hq]
  by_cases hi : I.Nonempty ∧ (I.card:ℝ) ≤ w
  · have ho (j) (hj : j ∈ I) (r) (hr : r ≠ v j) :
        w * ‖markedMatrix z (marginal z) I v r j‖ ≤ 1 := by
      simp only [markedMatrix,Matrix.of_apply,ite_eq_left hj,ite_eq_right hr,
        zero_sub,norm_mul,norm_neg]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.entry _) (norm_nonneg _))
        hw.le).trans
      unfold w
      linarith [h.centre j (v j)]
    apply (gain_bound hw (by norm_num : (2:ℝ) ≤ 1024) (by unfold w; linarith)
      hi.1 hi.2 (fun i j ↦ (h.entry (j,i)).trans (by norm_num)) hb ho).trans
    have hf (j : Fin m) : 0 ≤ letterGain w (permMatrix z)
        (markedMatrix z (marginal z) I v) I v j :=
      (sqrt_nonneg _).trans (gain_floor hw _ _ _ _ _)
    apply mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity)) _
      (prod_nonneg fun i _ ↦ hf i) (by positivity)
    apply prod_le_prod₀ (fun i _ ↦ hf i)
    intro j hj
    rw [letterGain,marked_sum z _ v (mem_filter.mp hj).1]
    exact h.factor _ _ _
  have hs : 1 ≤ soloProduct (free z I.card) I v := by
    apply one_le_prod₀
    intro j hj
    have hn : I.Nonempty := ⟨j,(mem_filter.mp hj).1⟩
    have hg : 1 ≤ √(I.card / w) := by
      rw [one_le_sqrt,le_div_iff₀ hw,one_mul]
      exact le_of_not_ge (fun hu ↦ hi ⟨hn,hu⟩)
    exact hg.trans (le_add_of_nonneg_right (by unfold Plan.variation; positivity) :
      √(I.card / w) ≤ free z I.card (v j))
  apply (hb.bound hw (by norm_num)).trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hs)
  exact mul_le_mul he (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hk hw.le) _) (by positivity) (norm_nonneg _)

end NearDisc
end
end
end Sudoku.Network
