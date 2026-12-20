module

public import Sudoku.HybridFrame

/-! # Exact observations for exposed rows, marked observations for all others -/

namespace Sudoku.Network.Masking
@[expose] public section
open Matrix SymbolAction Finset Real Function
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ} {c : ℝ}

abbrev PlanRows (m : ℕ) := Fin m → Choice m

def probe (c : ℝ) : Choice m → Kernel m
  | none => √(discount c m) • ((Fintype.card (X m):ℝ) • (1 : Kernel m))
  | some S => if Light S then marked S * rootMatrix m else 0

theorem probe_apply (c : ℝ) (o : Choice m) (v : X m → ℝ) :
    probe c o *ᵥ v = test c v o := by
  cases o with
  | none => rw [probe,Matrix.smul_mulVec,Matrix.smul_mulVec,one_mulVec,test]
  | some S =>
    rw [probe,test]
    split <;> simp only [mulVec_mulVec,zero_mulVec]

def observe (L : Rows m) (k : Fin m) (A : Kernel m) :=
  update L k (fun w j ↦ A j w)

theorem observe_slice (L : Rows m) (k : Fin m) (x : Labels m) :
    ∃ v : X m → ℝ, ∀ A : Kernel m, ∀ j,
      rowTensor (observe L k A) (update x k j) = (A *ᵥ v) j := by
  let g := fun z : Skeleton m ↦ ∏ i ∈ univ.erase k, L i (z.val i) (x i)
  refine ⟨fun w ↦ 𝔼 z : Skeleton m, if z.val k = w then g z else 0,?_⟩
  intro A j
  simp only [mulVec,dotProduct,mul_expect]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro z _
  rw [← mul_prod_erase _ _ (mem_univ k),update_self,observe,update_self]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  exact congrArg (_ * ·) (prod_congr rfl fun i hi ↦ by
    rw [update_of_ne (mem_erase.mp hi).1,update_of_ne (mem_erase.mp hi).1])

variable {ι : Type} [Fintype ι]

def Dominates (A : Kernel m) (B : ι → Kernel m) : Prop := ∀ v : X m → ℝ,
  (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ ∑ o, (B o *ᵥ v) ⬝ᵥ (B o *ᵥ v)

theorem observe_bound {A : Kernel m} {B : ι → Kernel m}
    (h : Dominates A B) (L : Rows m) (k : Fin m) :
    rms (rowTensor (observe L k A))^2 ≤
      ∑ o, rms (rowTensor (observe L k (B o)))^2 := by
  have := words_nonempty m
  have he (M : Rows m) : rms (rowTensor M)^2 =
      𝔼 x, 𝔼 j, rowTensor M (update x k j)^2 := by
    rw [rms_sq,resample k (fun x ↦ rowTensor M x^2)]
  simp only [he]
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  obtain ⟨v,hv⟩ := observe_slice L k x
  simp only [hv,expect_univ,NNRat.smul_def,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [dotProduct,← sq] using h v

variable [Nonempty ι] (A : Fin m → Kernel m) (B : Fin m → ι → Kernel m)

def rowCost (A : Fin m → Kernel m) := rms (rowTensor (fun i w j ↦ A i j w))^2

def chosen (T : Finset (Fin m)) (p : Fin m → ι) : Rows m :=
  fun i w j ↦ if i ∈ T then B i (p i) j w else A i j w

theorem chosen_bound (h : ∀ i, Dominates (A i) (B i)) (T : Finset (Fin m)) :
    rowCost A ≤ (Fintype.card ι : ℝ)^T.card *
      𝔼 p, rms (rowTensor (chosen A B T p))^2 := by
  induction T using Finset.induction_on with
  | empty =>
    have he (p : Fin m → ι) : chosen A B ∅ p = fun i w j ↦ A i j w := by
      funext i w j
      simp [chosen]
    simp [he,rowCost]
  | @insert k T hk ih =>
    have he (p : Fin m → ι) (o : ι) :
        chosen A B (insert k T) (update p k o) = observe (chosen A B T p) k (B k o) := by
      funext i w j
      by_cases hi : i = k
      · subst i
        simp [chosen,observe]
      simp [chosen,observe,hi]
    have hx (p : Fin m → ι) :
        observe (chosen A B T p) k (A k) = chosen A B T p := by
      funext i w j
      by_cases hi : i = k
      · subst i
        simp [chosen,observe,hk]
      simp [observe,hi]
    apply ih.trans
    rw [card_insert_of_notMem hk,pow_succ _ T.card,mul_assoc,
      ← resample k (fun p ↦ rms (rowTensor (chosen A B (insert k T) p))^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_expect]
    apply expect_le_expect
    intro p _
    simp only [he,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
      mul_inv_cancel_left₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)) : (0:ℝ) < _).ne']
    simpa only [hx] using observe_bound (h k) (chosen A B T p) k

theorem tensor_domination (h : ∀ i, Dominates (A i) (B i)) :
    rowCost A ≤ ∑ p : Fin m → ι, rowCost (fun i ↦ B i (p i)) := by
  have hc : (Fintype.card (Fin m → ι) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have he : (Fintype.card ι : ℝ)^(univ : Finset (Fin m)).card =
      Fintype.card (Fin m → ι) := by rw [card_univ,Fintype.card_fun,Nat.cast_pow]
  have hu (p : Fin m → ι) : chosen A B univ p = fun i w j ↦ B i (p i) j w := by
    funext i w j
    simp [chosen]
  simpa only [rowCost,hu,he,expect_univ,NNRat.smul_def,NNRat.cast_inv,
    NNRat.cast_natCast,mul_inv_cancel_left₀ hc] using chosen_bound A B h univ

def sector (b : Fin m → Bool) := rowCost (fun i ↦ part m (b i))

theorem W_sectors (m : ℕ) : 1 + W m ≤ ∑ b : Fin m → Bool, sector b := by
  have he : fullRoot m = fun _ w j ↦ rootMatrix m j w := by
    funext i w j
    exact congrArg (1 + ·) (polar_symm false w j)
  rw [W_fullRoot,he]
  exact tensor_domination (fun _ ↦ rootMatrix m) (fun _ ↦ part m)
    (fun _ v ↦ (split_norm v).le)

def hybridEnergy (c : ℝ) (p : PlanRows m) := rowCost (fun i ↦ probe c (p i))

def pattern (p : PlanRows m) := fun i ↦ (p i).isNone

theorem sector_bound (h : Hybrid c m) (b : Fin m → Bool) :
    sector b ≤ ∑ p ∈ univ.filter (fun p : PlanRows m ↦ pattern p = b), hybridEnergy c p := by
  let F := fun (i : Fin m) (o : Choice m) ↦ if o.isNone = b i then probe c o else 0
  have hh (i) : Dominates (part m (b i)) (F i) := by
    intro v
    apply (h (b i) v).trans_eq
    apply sum_congr rfl
    intro o _
    unfold F
    split <;> simp [probe_apply]
  apply (tensor_domination _ F hh).trans_eq
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  split
  · rename_i hp
    unfold F
    simp only [show ∀ i, (p i).isNone = b i from congrFun hp,ite_true,hybridEnergy]
  rename_i hp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  have he (x : Labels m) : rowTensor (fun i w j ↦ F i (p i) j w) x = 0 := by
    apply expect_eq_zero
    intro z _
    apply prod_eq_zero (mem_univ i)
    simp [F,show (p i).isNone ≠ b i from hi]
  simp [rowCost,rms_sq,he]

end
end
end Sudoku.Network.Masking
