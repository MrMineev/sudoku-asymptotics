module

public import Sudoku.ThinSkeleton
public import Sudoku.ExposedEnergy
import Mathlib.Tactic.FieldSimp

/-! # Significant eigenvectors of a split root operator -/

namespace Sudoku.Compression
@[expose] public section
open Network Masking Letters SymbolAction Matrix Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {b : Bool} {c r : ℝ} {w : X m → ℝ}

abbrev volume (m : ℕ) : ℝ := Fintype.card (X m)

theorem volume_pos (m : ℕ) : 0 < volume m := by
  have := words_nonempty m
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem part_symm (m : ℕ) (b : Bool) : (part m b)ᵀ = part m b := by
  rw [part,transpose_mul,root_transpose,transpose_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp [layer_symm,root_layer]

theorem part_square (m : ℕ) (b : Bool) :
    part m b * part m b = rootMatrix m * part m b := by
  have he (t) (ht : t ≤ m^2) : layer m t * (part m b * part m b) =
      layer m t * (rootMatrix m * part m b) := by
    rw [← mul_assoc,layer_part b ht,← mul_assoc,← root_layer,mul_assoc,layer_part b ht]
    split
    · rw [← root_layer,mul_assoc,layer_part b ht,ite_eq_left ‹_›,root_layer]
    simp
  calc
    _ = (∑ t ∈ range (m^2+1), layer m t) * (part m b * part m b) := by rw [layer_sum,one_mul]
    _ = (∑ t ∈ range (m^2+1), layer m t) * (rootMatrix m * part m b) := by
      rw [Finset.sum_mul,Finset.sum_mul]
      exact sum_congr rfl fun t ht ↦ he t (Nat.le_of_lt_succ (mem_range.mp ht))
    _ = _ := by rw [layer_sum,one_mul]

theorem part_transition (hr : r ≠ 0) (he : part m b *ᵥ w = r • w) :
    (transition m)^4 *ᵥ w = ((r / volume m)^8) • w := by
  have hd := volume_pos m
  have hv : rootMatrix m *ᵥ w = r • w := by
    apply smul_right_injective _ hr
    change r • (rootMatrix m *ᵥ w) = r • r • w
    rw [← mulVec_smul,← he,mulVec_mulVec,← part_square,← mulVec_mulVec,he,mulVec_smul,he]
  have ht : (transition m)^2 *ᵥ w = ((r / volume m)^4) • w := by
    apply smul_right_injective _ (pow_pos hd 4).ne'
    change volume m ^ 4 • ((transition m)^2 *ᵥ w) = volume m ^ 4 • _ • w
    rw [← Matrix.smul_mulVec,show volume m = (Fintype.card (X m):ℝ) from rfl,← root_four,
      sq (rootMatrix m)]
    simp only [← mulVec_mulVec,hv,mulVec_smul,smul_smul]
    congr 1
    unfold volume at *
    field_simp
  rw [show (4:ℕ) = 2+2 by rfl,pow_add,← mulVec_mulVec,ht,mulVec_smul,ht,smul_smul,← pow_add]

theorem transition_max (x : X m → ℝ) {B : ℝ} (h : ∀ i, |x i| ≤ B) (n : ℕ) :
    ∀ i, |((transition m)^n *ᵥ x) i| ≤ B := by
  induction n with
  | zero => simpa only [pow_zero,one_mulVec] using h
  | succ n ih =>
    intro i
    rw [pow_succ' (transition m),← mulVec_mulVec,Matrix.mulVec,dotProduct]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j, K i j * B := by
        apply sum_le_sum
        intro j _
        have hk : 0 ≤ K i j := by unfold K; split <;> positivity
        change |K i j * _| ≤ _
        rw [abs_mul,abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left (ih j) hk
      _ = B := by rw [← sum_mul,sum_K,one_mul]

def saving (c : ℝ) (b : Bool) (m : ℕ) := if b then discount c m else 1

theorem part_rate (hc : Hybrid c m) (hw : w ⬝ᵥ w = 1) (he : part m b *ᵥ w = r • w) :
    r^2 ≤ saving c b m * volume m ^ 2 := by
  have hd := volume_pos m
  cases b
  case true =>
    have h := hc true w
    simp only [Fintype.sum_option,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,
      ite_true,ite_false,sum_const_zero,add_zero,he,Masking.test,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,hw,mul_one] at h
    change _ ≤ discount c m * _
    rw [sq,show volume m = (Fintype.card (X m):ℝ) from rfl]
    apply h.trans_eq
    rw [← mul_assoc,← sq,mul_pow,sq_sqrt (show 0 ≤ discount c m from (exp_pos _).le)]
  simp only [saving,Bool.false_eq_true,ite_false,one_mul]
  by_cases hr : r = 0
  · simp [hr]
  have := words_nonempty m
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j ↦ |w j|) univ_nonempty
  have hp : 0 < |w i| := by
    by_contra! h
    have hz : w = 0 := funext fun j ↦ abs_nonpos_iff.mp ((hi j (mem_univ _)).trans h)
    simp [hz] at hw
  have ht := transition_max w (fun j ↦ hi j (mem_univ j)) 4 i
  rw [part_transition hr he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg
    (show 0 ≤ (r / volume m)^8 by positivity)] at ht
  have hu : (r / volume m)^8 ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) hp
  by_contra! hn
  have hl : 1 < (r / volume m)^2 := by
    rw [div_pow,lt_div_iff₀ (by positivity),one_mul]
    exact hn
  have hh := one_lt_pow₀ hl (by decide : (4:ℕ) ≠ 0)
  rw [← pow_mul] at hh
  exact (not_lt.mpr hu) hh

end
end
end Sudoku.Compression
