module

public import Sudoku.HighDecay
public import Sudoku.RowLimit

/-! # Transfer of high-degree decay to the polar root -/

namespace Sudoku.Network.Masking
@[expose] public section
open Matrix SymbolAction Finset Real Filter Letters
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem root_transpose (m : ℕ) : (rootMatrix m)ᵀ = rootMatrix m := by
  ext i j
  exact congrArg (1 + ·) (polar_symm false j i)

theorem root_layer (m t : ℕ) :
    rootMatrix m * layer m t = layer m t * rootMatrix m := by
  have h : Equivariant (rootMatrix m) := fun σ x y ↦
    congrArg (1 + ·) ((polar_feature m false).symbols σ x y)
  exact h.layer_comm t

theorem root_four (m : ℕ) :
    (rootMatrix m)^2 * (rootMatrix m)^2 =
      (Fintype.card (X m) : ℝ)^4 • (transition m)^2 := by
  have := words_nonempty m
  have hn : (Fintype.card (X m) : ℝ) ≠ 0 := by positivity
  have h := root_square m
  rw [root_transpose,← sq,inv_smul_eq_iff₀ hn] at h
  have hd : (Letters.density m)ᵀ = Letters.density m := by
    rw [← root_square,transpose_smul,transpose_mul,transpose_transpose]
  have ht : (transition m)ᵀ = transition m := by ext x y; exact K_symm y x
  have he := density_square m
  rw [hd,ht,← sq (transition m)] at he
  rw [h,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul]
  congr 1
  ring

private theorem halve {A : Kernel m} (ha : Aᵀ = A) {r : ℝ} (hr : 0 ≤ r)
    (v : X m → ℝ)
    (h : ((A * A) *ᵥ v) ⬝ᵥ ((A * A) *ᵥ v) ≤ r^2 * (v ⬝ᵥ v)) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ r * (v ⬝ᵥ v) := by
  apply le_of_sq_le_sq _ (mul_nonneg hr (SymbolAction.norm_nonneg _))
  have he : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ ((A * A) *ᵥ v) := by
    conv_lhs => lhs; rw [← vecMul_transpose,ha]
    rw [← dotProduct_mulVec,mulVec_mulVec]
  rw [he]
  apply le_trans _ ((mul_le_mul_of_nonneg_left h (SymbolAction.norm_nonneg v)).trans_eq
    (show v ⬝ᵥ v * (r^2 * (v ⬝ᵥ v)) = _ by ring))
  simpa only [dotProduct,← sq] using sum_mul_sq_le_sq_mul_sq univ v ((A * A) *ᵥ v)

def discount (c : ℝ) (m : ℕ) := exp (-c * (m:ℝ)^2)

theorem root_decay :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ t : ℕ, (m:ℝ)^2 < limitFactor * t →
      t ≤ m^2 → ∀ v : X m → ℝ, layer m t *ᵥ v = v →
        (rootMatrix m *ᵥ v) ⬝ᵥ (rootMatrix m *ᵥ v) ≤
          discount c m * (((Fintype.card (X m):ℝ) • v) ⬝ᵥ ((Fintype.card (X m):ℝ) • v)) := by
  have hl : 0 < limitFactor := lt_of_lt_of_le (by unfold threshold; positivity)
    (le_max_left _ _)
  obtain ⟨c,hc,h⟩ := high_decay (inv_pos.mpr hl)
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [h] with m hm t ht hu v hv
  have hd := hm t ((inv_mul_le_iff₀ hl).mpr ht.le) hu v hv
  let D := (Fintype.card (X m):ℝ)
  let r := discount (c/4) m * D^2
  have hr : 0 ≤ r := by unfold r discount; positivity
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← mul_assoc]
  change _ ≤ _ * D * D * _
  rw [mul_assoc _ D D,← sq D]
  apply halve (root_transpose m) hr
  rw [← sq (rootMatrix m)]
  apply halve (show ((rootMatrix m)^2)ᵀ = _ by rw [sq,transpose_mul,root_transpose])
    (sq_nonneg r)
  rw [root_four,Matrix.smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity))
    (by positivity)).trans
  have he : exp (-c * (m:ℝ)^2) = discount (c/4) m ^ 4 := by
    rw [discount,← exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [he]
  unfold r D
  exact le_of_eq (by ring)

end
end
end Sudoku.Network.Masking
