module

public import Sudoku.ColourStabilizer
public import Sudoku.StarForm

/-! # Bound the total quadratic form over all colour stabilizers -/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Finset Equiv Equiv.Perm Function
open scoped Classical
noncomputable section
variable {m : ℕ} {a : Symbol m} {S D : Positions m} {σ τ : Perm (Symbol m)}
  {c : Paint m} {V : Submodule ℝ (X m → ℝ)} {L : ℝ} {v : X m → ℝ}

theorem InvariantOn.move_mem (hV : InvariantOn D V) (hs : S ⊆ D)
    (h : σ ∈ inside S) (hv : v ∈ V) : move σ *ᵥ v ∈ V := by
  induction S using Finset.induction_on generalizing σ with
  | empty =>
    rw [show σ = 1 from Perm.ext fun i ↦ mem_inside.mp h i (notMem_empty _),move_one,one_mulVec]
    exact hv
  | @insert a S ha ih =>
    have he := hV a (hs (mem_insert_self _ _)) (σ a) (hs (inside_maps h (mem_insert_self _ _)))
      _ (ih ((subset_insert _ _).trans hs) (inside_remove h))
    rwa [mulVec_mulVec,move_mul,← mul_assoc,swap_mul_self,one_mul] at he

theorem stab_inv (h : σ ∈ stabilizer S c) : σ⁻¹ ∈ stabilizer S c := by
  refine mem_filter.mpr ⟨inside_inv (mem_filter.mp h).1,?_⟩
  funext i
  exact (congrFun (mem_filter.mp h).2 (σ.symm i)).symm.trans
    (congrArg c (σ.apply_symm_apply _))

theorem stab_mul (h : σ ∈ stabilizer S c) (k : τ ∈ stabilizer S c) :
    σ * τ ∈ stabilizer S c := by
  refine mem_filter.mpr ⟨inside_mul (mem_filter.mp h).1 (mem_filter.mp k).1,?_⟩
  exact (Function.comp_assoc c σ τ).symm.trans (by rw [(mem_filter.mp h).2,(mem_filter.mp k).2])

theorem stab_pos (S : Positions m) (c : Paint m) : (0:ℝ) < (stabilizer S c).card :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_inside.mpr fun _ _ ↦ rfl,rfl⟩⟩)

theorem pool_transpose (S : Positions m) (c : Paint m) : (pool S c)ᵀ = pool S c := by
  rw [pool,transpose_sum]
  apply sum_equiv (Equiv.inv _)
  · intro σ
    exact ⟨stab_inv,fun h ↦ by simpa using stab_inv h⟩
  exact fun σ _ ↦ move_transpose σ

theorem pool_square (S : Positions m) (c : Paint m) :
    pool S c * pool S c = ((stabilizer S c).card : ℝ) • pool S c := by
  rw [Nat.cast_smul_eq_nsmul,← sum_const]
  unfold pool
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro σ h
  rw [Finset.mul_sum]
  apply sum_equiv (Equiv.mulLeft σ)
  · intro τ
    exact ⟨stab_mul h,fun k ↦ by simpa using stab_mul (stab_inv h) k⟩
  exact fun τ _ ↦ move_mul σ τ

theorem pool_mem (hV : InvariantOn D V) (hs : S ⊆ D) (hv : v ∈ V) (c : Paint m) :
    pool S c *ᵥ v ∈ V := by
  rw [pool,sum_mulVec]
  exact V.sum_mem fun _ h ↦ hV.move_mem hs (mem_filter.mp h).1 hv

theorem pool_pair (S : Positions m) (c : Paint m) (v w : X m → ℝ) :
    (pool S c *ᵥ v) ⬝ᵥ (pool S c *ᵥ w) = (stabilizer S c).card * (v ⬝ᵥ (pool S c *ᵥ w)) := by
  conv_lhs => lhs; rw [← vecMul_transpose,pool_transpose]
  rw [← dotProduct_mulVec,mulVec_mulVec,pool_square,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem pool_comm (ha : a ∉ S) (c : Paint m) :
    pool S c * spokes a S = spokes a S * pool S c := by
  rw [pool,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro σ h
  have hi := (mem_filter.mp h).1
  have he : S.image σ = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun _ ↦ inside_maps hi) (card_image_of_injective S σ.injective).ge
  rw [move_spokes,he,mem_inside.mp hi _ ha]

theorem pool_step (hV : InvariantOn D V) (hl : Short D V L) (hs : S ⊆ D)
    (ha : a ∈ D) (hn : a ∉ S) (hv : v ∈ V) (c : Paint m) :
    ∑ j, v ⬝ᵥ (pool (insert a S) (update c a j) *ᵥ v) ≤
      (m + L) * (v ⬝ᵥ (pool S c *ᵥ v)) := by
  have h := spokes_form hV hl hs ha hn (pool_mem hV hs hv c)
  rw [mulVec_mulVec,← pool_comm hn,← mulVec_mulVec,pool_pair,pool_pair,
    mulVec_mulVec,pool_comm hn,← mulVec_mulVec,mul_left_comm L] at h
  rw [← dotProduct_sum,← sum_mulVec,pool_insert hn,← mulVec_mulVec,add_mulVec,
    Matrix.smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,add_mul]
  exact add_le_add le_rfl (le_of_mul_le_mul_left h (stab_pos S c))

def paints (S : Positions m) (z : Paint m) :=
  univ.filter fun c : Paint m ↦ ∀ i ∉ S, c i = z i

theorem paint_insert {R : Type} [AddCommMonoid R] (ha : a ∉ S) (z : Paint m) (f : Paint m → R) :
    ∑ c ∈ paints (insert a S) z, f c =
      ∑ c ∈ paints S z, ∑ j, f (update c a j) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ ↦ update p.1 a p.2) (fun c _ ↦ (update c a (z a),c a))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _,fun i hi ↦ ?_⟩
    simp only [mem_insert,not_or] at hi
    rw [update_of_ne hi.1]
    exact (mem_filter.mp (mem_product.mp hp).1).2 i hi.2
  · intro c hc
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i hi ↦ ?_⟩,mem_univ _⟩
    by_cases he : i = a
    · simp [he]
    simp only [update_of_ne he]
    exact (mem_filter.mp hc).2 i (by simp [he,hi])
  · intro p hp
    simp [← (mem_filter.mp (mem_product.mp hp).1).2 a ha]
  · intro c _
    simp
  · exact fun _ _ ↦ rfl

theorem pool_bound (hV : InvariantOn D V) (hl : Short D V L) (hL : 0 ≤ L)
    (hs : S ⊆ D) (hv : v ∈ V) (z : Paint m) :
    ∑ c ∈ paints S z, v ⬝ᵥ (pool S c *ᵥ v) ≤ (m + L)^S.card * (v ⬝ᵥ v) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : paints ∅ z = {z} := by ext; simp [paints,funext_iff]
    simp [he,pool_empty]
  | @insert a S ha ih =>
    have h := (insert_subset_iff.mp hs)
    rw [paint_insert ha,card_insert_of_notMem ha,pow_succ' _ S.card,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih h.2) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun c _ ↦ pool_step hV hl h.2 h.1 ha hv c

end
end
end Sudoku.SymbolAction
