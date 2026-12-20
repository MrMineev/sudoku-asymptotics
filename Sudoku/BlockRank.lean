module

public import Sudoku.PoolForm

/-! # A factorial rank bound without classifying permutation modules

Every colouring in the orbit of a witness has a nonzero invariant vector
for its stabilizer. Their stabilizer sizes sum to the full group order.
-/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Finset Equiv Equiv.Perm Module
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Positions m} {V : Submodule ℝ (X m → ℝ)} {L : ℝ}

theorem pool_nonneg (D : Positions m) (c : Paint m) (v : X m → ℝ) :
    0 ≤ v ⬝ᵥ (pool D c *ᵥ v) := by
  apply nonneg_of_mul_nonneg_right _ (stab_pos D c)
  rw [← pool_pair]
  exact norm_nonneg _

theorem pool_witness (hV : InvariantOn D V) {v : X m → ℝ} (hv : v ∈ V)
    {x : X m} (hx : v x ≠ 0) :
    ∃ w ∈ V, w ≠ 0 ∧ pool D x.val *ᵥ w = ((stabilizer D x.val).card : ℝ) • w := by
  refine ⟨_,pool_mem hV (Subset.refl D) hv x.val,?_,?_⟩
  · intro h
    have he := congrFun h x
    rw [pool,sum_mulVec,Finset.sum_apply] at he
    have hf (σ) (hσ : σ ∈ stabilizer D x.val) : (move σ *ᵥ v) x = v x := by
      rw [move_apply,Function.comp_apply,show act σ x = x from Subtype.ext (mem_filter.mp hσ).2]
    rw [sum_congr rfl hf,sum_const,nsmul_eq_mul,Pi.zero_apply] at he
    exact mul_ne_zero (stab_pos D x.val).ne' hx he
  rw [mulVec_mulVec,pool_square,Matrix.smul_mulVec]

theorem pool_trace (b : Resolution V) (c : Paint m) {w : X m → ℝ}
    (hw : w ∈ V) (hn : w ≠ 0) (he : pool D c *ᵥ w = ((stabilizer D c).card : ℝ) • w) :
    ((stabilizer D c).card : ℝ) ≤ ∑ i, b.vec i ⬝ᵥ (pool D c *ᵥ b.vec i) := by
  have hp : 0 < w ⬝ᵥ w := lt_of_le_of_ne (norm_nonneg _)
    (Ne.symm fun h ↦ hn (dotProduct_self_eq_zero.mp h))
  apply le_of_mul_le_mul_right _ hp
  rw [b.pair w hw w hw,mul_sum,sum_mul]
  conv_rhs => arg 2; ext i; rw [← b.pair w hw w hw]
  apply sum_le_sum
  intro i _
  have h : ((pool D c *ᵥ b.vec i) ⬝ᵥ w)^2 ≤
      ((pool D c *ᵥ b.vec i) ⬝ᵥ (pool D c *ᵥ b.vec i)) * (w ⬝ᵥ w) := by
    simpa only [dotProduct,← sq] using sum_mul_sq_le_sq_mul_sq univ (pool D c *ᵥ b.vec i) w
  rw [pool_pair,dotProduct_comm _ w,dotProduct_mulVec,← mulVec_transpose,pool_transpose,he,
    smul_dotProduct,smul_eq_mul,mul_pow] at h
  exact le_of_mul_le_mul_left (by simpa only [sq,mul_assoc] using h) (stab_pos D c)

theorem orbit_trace (hV : InvariantOn D V) (b : Resolution V) {v : X m → ℝ} (hv : v ∈ V)
    {x : X m} (hx : v x ≠ 0) :
    (D.card.factorial : ℝ) ≤ ∑ c ∈ paints D x.val, ∑ i, b.vec i ⬝ᵥ (pool D c *ᵥ b.vec i) := by
  let f := fun σ : Perm (Symbol m) ↦ (act σ x).val
  have hf (σ) (h : σ ∈ inside D) : f σ ∈ paints D x.val :=
    mem_filter.mpr ⟨mem_univ _,fun i hi ↦ congrArg x.val (mem_inside.mp h i hi)⟩
  rw [← inside_card,← nsmul_one,← sum_const,← sum_fiberwise_of_maps_to hf]
  apply sum_le_sum
  intro c _
  by_cases ht : ((inside D).filter fun σ ↦ f σ = c).Nonempty
  · obtain ⟨σ,hσ⟩ := ht
    obtain ⟨hs,rfl⟩ := mem_filter.mp hσ
    have hu : (move σ⁻¹ *ᵥ v) (act σ x) ≠ 0 := by
      rw [move_apply,Function.comp_apply,← act_mul,mul_inv_cancel]
      exact hx
    obtain ⟨w,hw,hn,he⟩ := pool_witness hV (hV.move_mem (Subset.refl D) (inside_inv hs) hv) hu
    apply le_trans _ (pool_trace b _ hw hn he)
    rw [sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun τ ↦ σ⁻¹ * τ)
    · intro τ hτ
      obtain ⟨hτ,heq⟩ := mem_filter.mp hτ
      refine mem_filter.mpr ⟨inside_mul (inside_inv hs) hτ,?_⟩
      change (act (σ * (σ⁻¹ * τ)) x).val = f σ
      rwa [mul_inv_cancel_left]
    exact fun _ _ _ _ h ↦ mul_left_cancel h
  rw [not_nonempty_iff_eq_empty.mp ht,sum_empty]
  exact sum_nonneg fun _ _ ↦ pool_nonneg _ _ _

theorem block_rank (hV : InvariantOn D V) (hl : Short D V L) (hL : 0 ≤ L)
    {v : X m → ℝ} (hv : v ∈ V) (hn : v ≠ 0) :
    (D.card.factorial : ℝ) ≤ finrank ℝ V * (m + L)^D.card := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨b,_⟩ := resolution (V := V) (A := 1) transpose_one (fun x h ↦ by rwa [one_mulVec])
  apply (orbit_trace hV b hv hx).trans
  rw [sum_comm]
  conv_rhs => rw [← Fintype.card_fin (finrank ℝ V),← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  simpa only [b.unit,mul_one] using pool_bound hV hl hL (Subset.refl D) (b.mem i) x.val

end
end
end Sudoku.SymbolAction
