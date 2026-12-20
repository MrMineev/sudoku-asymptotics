module

public import Sudoku.HighTrace

/-! # Sums of transpositions with a common endpoint -/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section
variable {m : ℕ} {a b : Symbol m} {S D : Positions m}

def move (σ : Perm (Symbol m)) : Kernel m :=
  .of fun x y ↦ if act σ x = y then 1 else 0

theorem move_apply (σ : Perm (Symbol m)) (v : X m → ℝ) :
    move σ *ᵥ v = v ∘ act σ := by
  funext x
  simp [move,mulVec,dotProduct]

theorem move_mul (σ τ : Perm (Symbol m)) : move σ * move τ = move (σ*τ) := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec,move_apply,move_apply,move_apply]
  rfl

theorem move_one : move (1 : Perm (Symbol m)) = 1 := by
  apply mulVec_injective
  funext v
  rw [move_apply,one_mulVec]
  rfl

theorem move_transpose (σ : Perm (Symbol m)) : (move σ)ᵀ = move σ⁻¹ := by
  ext x y
  have he : act σ y = x ↔ act σ⁻¹ x = y := (act σ).eq_symm_apply.symm.trans eq_comm
  simp [move,he]

def spokes (a : Symbol m) (S : Positions m) := ∑ b ∈ S, move (swap a b)

theorem spokes_symm (a : Symbol m) (S : Positions m) : (spokes a S)ᵀ = spokes a S := by
  simp [spokes,transpose_sum,move_transpose]

theorem move_spokes (σ : Perm (Symbol m)) (a : Symbol m) (S : Positions m) :
    move σ * spokes a S = spokes (σ a) (S.image σ) * move σ := by
  rw [spokes,spokes,Finset.mul_sum,Finset.sum_mul,sum_image σ.injective.injOn]
  exact sum_congr rfl fun i _ ↦ by rw [move_mul,move_mul,mul_swap_eq_swap_mul]

theorem spokes_comm (ha : a ∉ S) (hb : b ∈ S) :
    spokes b (S.erase b) * spokes a S = spokes a S * spokes b (S.erase b) := by
  unfold spokes at *
  rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : S.image (swap b i) = S := by
    ext x
    rw [mem_image]
    have hx (y : Symbol m) (hy : y ∈ S) : swap b i y ∈ S := by
      rw [swap_apply_def]
      split_ifs <;> first | exact hb | exact (mem_erase.mp hi).2 | exact hy
    exact ⟨fun ⟨y,hy,e⟩ ↦ e ▸ hx y hy,fun hx' ↦ ⟨_,hx x hx',swap_apply_self _ _ _⟩⟩
  change move _ * spokes a S = spokes a S * _
  rw [move_spokes,h,swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hb ha).symm
    (ne_of_mem_of_not_mem (mem_erase.mp hi).2 ha).symm]

theorem spokes_step (ha : a ∉ S) (hb : b ∈ S) :
    move (swap a b) * spokes a S = 1 + spokes b (S.erase b) * move (swap a b) := by
  have h : (S.erase b).image (swap a b) = S.erase b := by
    conv_rhs => rw [← image_id (s := S.erase b)]
    apply image_congr
    exact fun i hi ↦ swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (mem_erase.mp hi).2 ha)
      (mem_erase.mp hi).1
  have he : spokes a S = move (swap a b) + spokes a (S.erase b) :=
    (add_sum_erase _ _ hb).symm
  rw [he,Matrix.mul_add,move_mul,swap_mul_self,move_one,move_spokes,h,swap_apply_left]

def InvariantOn (D : Positions m) (V : Submodule ℝ (X m → ℝ)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ v ∈ V, move (swap a b) *ᵥ v ∈ V

theorem InvariantOn.spokes_mem {V : Submodule ℝ (X m → ℝ)} (hv : InvariantOn D V)
    (ha : a ∈ D) (hs : S ⊆ D) {v} (h : v ∈ V) : spokes a S *ᵥ v ∈ V := by
  rw [spokes,sum_mulVec]
  exact V.sum_mem fun b hb ↦ hv a ha b (hs hb) v h

end
end
end Sudoku.SymbolAction
