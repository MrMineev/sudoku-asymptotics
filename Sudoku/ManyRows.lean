module

public import Sudoku.SectorTensor
import Mathlib.Tactic.FieldSimp

/-! # Exponential decay for a positive fraction of high rows -/

namespace Sudoku.Compression
@[expose] public section
open Network Masking Finset Real Filter
open scoped Classical
noncomputable section
variable {m : ℕ} {c γ η δ : ℝ}

theorem sector_compressed [NeZero m] (h : Compressible c γ η m)
    (ht : ∀ A : Maps m, (∀ i, Thin γ (A i)) →
      volume m ^ m * lengthSq (onSkeleton fun i ↦ tensor (A i)) ≤
        (skeletonCount m:ℝ)^2 * exp (η * (m:ℝ)^3)) (b : Fin m → Bool) :
    sector b ≤ discount c m ^ (exposed b).card * exp (2*η * (m:ℝ)^3) := by
  have hv := volume_pos m
  have hs : 0 < (skeletonCount m:ℝ) := Nat.cast_pos.mpr (skeleton_pos _)
  have hd : 0 < discount c m := exp_pos _
  obtain ⟨A,ha,he⟩ := compress_grid h b
  rw [sector_norm]
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (ht A ha)
    (show 0 ≤ discount c m ^ (exposed b).card * exp (η * (m:ℝ)^3) /
      (skeletonCount m:ℝ)^2 by positivity) |>.trans_eq ?_)
  · exact le_of_eq (by field_simp)
  rw [show 2*η * (m:ℝ)^3 = η * (m:ℝ)^3 + η * (m:ℝ)^3 by ring,exp_add]
  field_simp

theorem sector_many (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, Hybrid c m → ∀ b : Fin m → Bool, δ * m ≤ ((exposed b).card:ℝ) →
      sector b ≤ exp (-(c*δ/2) * (m:ℝ)^3) := by
  have hη : 0 < c*δ/4 := by positivity
  obtain ⟨γ,hγ,ht⟩ := thin_skeleton hη
  filter_upwards [ht,compressible hc hγ hη,eventually_gt_atTop 0] with m h hm hp hh b hb
  let _ : NeZero m := ⟨hp.ne'⟩
  apply (sector_compressed (hm hh) h b).trans
  rw [discount,← exp_nat_mul,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ c * (m:ℝ)^2)]

theorem sum_sectors {s : Finset (Fin m → Bool)} {a : ℝ}
    (h : ∀ b ∈ s, sector b ≤ exp a) : ∑ b ∈ s, sector b ≤ exp ((m:ℝ) + a) := by
  have hs : (s.card:ℝ) ≤ (2:ℝ)^m := by
    exact_mod_cast (show s.card ≤ 2^m by simpa using card_le_univ s)
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul,exp_add]
  apply mul_le_mul_of_nonneg_right (hs.trans _) (exp_pos _).le
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) m

def nontrivialRows (m : ℕ) := (univ : Finset (Fin m → Bool)).erase (fun _ ↦ false)

def many (δ : ℝ) (m : ℕ) := (nontrivialRows m).filter fun b ↦ δ * m ≤ ((exposed b).card:ℝ)

def few (δ : ℝ) (m : ℕ) := (nontrivialRows m).filter fun b ↦ ((exposed b).card:ℝ) < δ * m

theorem many_rows (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∑ b ∈ many δ m, sector b ≤ exp (-(m:ℝ)) := by
  obtain ⟨c,hc,hh⟩ := hybrid_frame
  obtain ⟨n,hn⟩ := exists_nat_ge (2/(c*δ/2))
  filter_upwards [hh,sector_many hc hδ,eventually_ge_atTop n] with m h he hm
  apply (sum_sectors (s := many δ m) (fun b hb ↦ he h b (mem_filter.mp hb).2)).trans
  have ht : 2 ≤ c*δ/2 * (m:ℝ)^2 := by
    apply (div_le_iff₀' (by positivity : 0 < c*δ/2)).mp
    exact hn.trans (by exact_mod_cast hm.trans (Nat.le_self_pow (by decide : 2 ≠ 0) m))
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) m)]

theorem W_few (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, W m ≤ smallTotal m + ∑ b ∈ few δ m, sector b + exp (-(m:ℝ)) := by
  filter_upwards [W_split,many_rows hδ] with m h he
  have hu : wholeTotal m = ∑ b ∈ few δ m, sector b + ∑ b ∈ many δ m, sector b := by
    have eq : many δ m = (nontrivialRows m).filter
        (fun b ↦ ¬ ((exposed b).card:ℝ) < δ*m) := by ext; simp [many]
    rw [eq]
    exact (sum_filter_add_sum_filter_not (nontrivialRows m)
      (fun b ↦ ((exposed b).card:ℝ) < δ*m) sector).symm
  rw [hu] at h
  linarith

end
end
end Sudoku.Compression
