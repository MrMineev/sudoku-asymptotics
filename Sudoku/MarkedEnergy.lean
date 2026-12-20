module

public import Sudoku.SymbolDegree

/-! # Tensorizing the marked-position inequality on the skeleton law -/

namespace Sudoku.Network
@[expose] public section
open Finset Function Matrix SymbolAction
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ}

abbrev Rows (m : ℕ) := Fin m → Feature m (X m)
abbrev Mask (m : ℕ) := Fin m → Positions m

def rowTensor (L : Rows m) (x : Fin m → X m) :=
  𝔼 z : Skeleton m, ∏ i, L i (z.val i) (x i)

def restrictRow (L : Rows m) (k : Fin m) (S : Positions m) : Rows m :=
  update L k fun w ↦ marked S *ᵥ L k w

theorem restrict_apply (L : Rows m) (k : Fin m) (S : Positions m) (x : Fin m → X m) :
    (fun j ↦ rowTensor (restrictRow L k S) (update x k j)) =
      marked S *ᵥ (fun j ↦ rowTensor L (update x k j)) := by
  have he (M : Rows m) (j : X m) : rowTensor M (update x k j) =
      𝔼 z : Skeleton m, M k (z.val k) j *
        ∏ i ∈ univ.erase k, M i (z.val i) (x i) := by
    apply expect_congr rfl
    intro z _
    rw [← mul_prod_erase _ _ (mem_univ k),update_self]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi ↦
      congrArg (M i _) (update_of_ne (mem_erase.mp hi).1 j x))
  funext j
  change _ = ∑ i, marked S j i * rowTensor L (update x k i)
  simp only [he,mul_expect]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro z _
  have hh : (∏ i ∈ univ.erase k, restrictRow L k S i (z.val i) (x i)) =
      ∏ i ∈ univ.erase k, L i (z.val i) (x i) := by
    exact prod_congr rfl fun i hi ↦ by rw [restrictRow,update_of_ne (mem_erase.mp hi).1]
  rw [hh,restrictRow,update_self,mulVec,dotProduct,sum_mul]
  exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

theorem restrict_bound (L : Rows m) (k : Fin m) :
    rms (rowTensor L)^2 ≤ ∑ S, rms (rowTensor (restrictRow L k S))^2 := by
  have := words_nonempty m
  have he (M : Rows m) : rms (rowTensor M)^2 =
      𝔼 x, 𝔼 j, rowTensor M (update x k j)^2 := by rw [rms_sq,resample k (fun x ↦ rowTensor M x^2)]
  simp only [he]
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  let v (j) := rowTensor L (update x k j)
  have hu (S : Positions m) (j) : rowTensor (restrictRow L k S) (update x k j) =
      (marked S *ᵥ v) j := congrFun (restrict_apply L k S x) j
  simp only [hu,expect_univ,NNRat.smul_def,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [dotProduct,← sq] using marked_bound v

def selected (L : Rows m) (T : Finset (Fin m)) (p : Mask m) : Rows m :=
  fun i w ↦ if i ∈ T then marked (p i) *ᵥ L i w else L i w

theorem select_bound (L : Rows m) (T : Finset (Fin m)) :
    rms (rowTensor L)^2 ≤ (Fintype.card (Positions m) : ℝ)^T.card *
      𝔼 p, rms (rowTensor (selected L T p))^2 := by
  induction T using Finset.induction_on with
  | empty =>
    have he (p : Mask m) : selected L ∅ p = L := by funext i w; simp [selected]
    simp [he]
  | @insert k T hk ih =>
    have he (p : Mask m) (S : Positions m) :
        selected L (insert k T) (update p k S) = restrictRow (selected L T p) k S := by
      funext i w
      by_cases hi : i = k
      · subst i
        simp [selected,restrictRow,hk]
      simp [selected,restrictRow,hi]
    apply ih.trans
    rw [card_insert_of_notMem hk,pow_succ _ T.card,mul_assoc,
      ← resample k (fun p ↦ rms (rowTensor (selected L (insert k T) p))^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_expect]
    apply expect_le_expect
    intro p _
    simp only [he,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
      mul_inv_cancel_left₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := Positions m)) : (0:ℝ) < _).ne']
    exact restrict_bound _ k

theorem tensor_frame (L : Rows m) :
    rms (rowTensor L)^2 ≤ ∑ p : Mask m, rms (rowTensor (selected L univ p))^2 := by
  have hc : (Fintype.card (Mask m) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have he : (Fintype.card (Positions m) : ℝ)^(univ : Finset (Fin m)).card =
      Fintype.card (Mask m) := by rw [card_univ,Fintype.card_fun,Nat.cast_pow]
  simpa only [he,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
    mul_inv_cancel_left₀ hc] using select_bound L univ

def fullRoot (m : ℕ) : Rows m := fun _ w j ↦ 1 + polar m false w j

theorem fullRoot_gram (k : Fin m) (x y : X m) :
    (𝔼 j, fullRoot m k x j * fullRoot m k y j) = 1 + absolute m x y := by
  have := words_nonempty m
  have he (w : X m) : (𝔼 j, polar m false w j) = 0 := by
    rw [expect_univ,(polar_feature m false).centred,smul_zero]
  simp only [fullRoot,add_mul,mul_add,one_mul,mul_one,expect_add_distrib,he,
    Fintype.expect_const,polar_gram,add_zero,zero_add]

theorem W_fullRoot (m : ℕ) : 1 + W m = rms (rowTensor (fullRoot m))^2 := by
  rw [W,add_comm,sub_add_cancel,rms_sq]
  simp only [rowTensor,sq,expect_mul_expect,← prod_mul_distrib]
  symm
  rw [expect_comm]
  apply expect_congr rfl
  intro z _
  rw [expect_comm]
  apply expect_congr rfl
  intro w _
  rw [← prod_mean (fun i j ↦ fullRoot m i (z.val i) j * fullRoot m i (w.val i) j)]
  simp only [fullRoot_gram]

def markedEnergy (p : Mask m) := rms (rowTensor (selected (fullRoot m) univ p))^2

theorem W_marked (m : ℕ) : 1 + W m ≤ ∑ p : Mask m, markedEnergy p := by
  rw [W_fullRoot]
  exact tensor_frame _

end
end
end Sudoku.Network
