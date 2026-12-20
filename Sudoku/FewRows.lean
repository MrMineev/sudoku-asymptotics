module

public import Sudoku.PinMesh

/-! # Removing every nonempty high-row sector from the spectral estimate -/

namespace Sudoku.Compression
@[expose] public section
open Network Masking Pinning Finset Real Filter Topology
open scoped Classical
noncomputable section
variable {m : ℕ} {c η δ : ℝ}

theorem exposed_pos {b : Fin m → Bool} (hb : b ∈ nontrivialRows m) :
    1 ≤ (exposed b).card := by
  by_contra! h
  have he := card_eq_zero.mp (show (exposed b).card = 0 by omega)
  apply (mem_erase.mp hb).1
  funext i
  have hi : i ∉ exposed b := by simp [he]
  simpa [exposed] using hi

theorem few_rows : ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ m : ℕ in atTop, ∑ b ∈ few δ m, sector b ≤ exp (-(m:ℝ)) := by
  obtain ⟨c,hc,hh⟩ := hybrid_frame
  let η := min (c/32) (1/4096)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  let δ := min η (Pinning.radius η / 40)
  have hr := Pinning.radius_pos hη
  refine ⟨δ,lt_min hη (by positivity),?_⟩
  filter_upwards [hh,raw_small hη (min_le_right _ _),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/c))] with m h ht hm
  have he (b : Fin m → Bool) (hb : b ∈ few δ m) :
      sector b ≤ exp (-(c/2)*(m:ℝ)^2) := by
    obtain ⟨hp,hl⟩ := mem_filter.mp hb
    have hn := exposed_pos hp
    have hu := ht b hn
      (hl.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
      (hl.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
    apply (sector_exposed h b).trans
    apply (mul_le_mul_of_nonneg_left hu (pow_nonneg (exp_pos _).le _)).trans
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    have hd : η ≤ c/32 := min_le_left _ _
    have hi : (1:ℝ) ≤ (exposed b).card := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hd
      (by positivity : 0 ≤ ((exposed b).card:ℝ) * (m:ℝ)^2),
      mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ c * (m:ℝ)^2)]
  apply (sum_sectors he).trans
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hm)
    (Nat.cast_nonneg (α := ℝ) m)]

theorem high_rows :
    ∀ᶠ m : ℕ in atTop, wholeTotal m ≤ 2 * exp (-(m:ℝ)) := by
  obtain ⟨δ,hδ,h⟩ := few_rows
  filter_upwards [h,many_rows hδ] with m hf hm
  have eq : many δ m = (nontrivialRows m).filter
      (fun b ↦ ¬ ((exposed b).card:ℝ) < δ*m) := by ext; simp [many]
  rw [eq] at hm
  rw [two_mul]
  exact (sum_filter_add_sum_filter_not (nontrivialRows m)
    (fun b ↦ ((exposed b).card:ℝ) < δ*m) sector).symm.le.trans (add_le_add hf hm)

theorem W_small :
    ∀ᶠ m : ℕ in atTop, W m ≤ smallTotal m + 2 * exp (-(m:ℝ)) := by
  filter_upwards [W_split,high_rows] with m h ht
  exact h.trans (add_le_add le_rfl ht)

theorem W_of_smallTotal
    (h : Tendsto (fun m : ℕ ↦ smallTotal m / (m:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ W m / (m:ℝ)^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ ↦ 2 / (m:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun m : ℕ ↦ smallTotal m / (m:ℝ)^2 +
    2 / (m:ℝ)^2) atTop (𝓝 0) by simpa using h.add ht)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    let _ : NeZero m := ⟨by omega⟩
    exact div_nonneg (W_nonneg m) (sq_nonneg _)
  filter_upwards [W_small] with m hm
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m))]

theorem statement_of_smallTotal
    (h : Tendsto (fun m : ℕ ↦ smallTotal m / (m:ℝ)^2) atTop (𝓝 0)) :
    SudokuTarget.Statement :=
  statement_of_subquadratic_W (W_of_smallTotal h)

end
end
end Sudoku.Compression
