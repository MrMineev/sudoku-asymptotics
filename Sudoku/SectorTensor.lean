module

public import Sudoku.RowCompression

/-! # Successive row compression for the balanced skeleton -/

namespace Sudoku.Compression
@[expose] public section
open Network Masking Matrix Finset Real
open Function (update update_self update_of_ne)
open scoped Classical
noncomputable section
variable {m : ℕ} {c γ η : ℝ}

def slice (B : Fin m → WordMap m) (k : Fin m) (x : Grid m) (y : Word m) :=
  ∑ w : Skeleton m, if (w.val k).val = y then
    ∏ i ∈ univ.erase k, B i (x i) (w.val i).val else 0

theorem slice_apply (B : Fin m → WordMap m) (k : Fin m) (x : Grid m)
    (A : WordMap m) (y : Word m) :
    (A *ᵥ slice B k x) y = onSkeleton (update B k A) (update x k y) := by
  simp only [slice,mulVec,dotProduct,Finset.mul_sum,onSkeleton]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← mul_prod_erase _ _ (mem_univ k),update_self,update_self]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  exact congrArg (_ * ·) (prod_congr rfl fun i hi ↦ by
    rw [update_of_ne (mem_erase.mp hi).1,update_of_ne (mem_erase.mp hi).1])

theorem slice_sum (B : Fin m → WordMap m) (k : Fin m) (A : WordMap m) :
    ∑ x, mass (A *ᵥ slice B k x) =
      (Fintype.card (Word m):ℝ) * lengthSq (onSkeleton (update B k A)) := by
  let p (z : Grid m × Word m) := (update z.1 k z.2,z.1 k)
  have hp : Function.Involutive p := by intro z; simp [p,Function.update_idem]
  let f (x : Grid m) := ‖onSkeleton (update B k A) x‖^2
  have he := Fintype.sum_bijective p hp.bijective (fun z ↦ f (p z).1)
    (fun z ↦ f z.1) (fun _ ↦ rfl)
  simpa only [Fintype.sum_prod_type,p,f,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,
    mass_length,lengthSq,slice_apply] using he

theorem compress_one [NeZero m] (h : Compressible c γ η m) (B : Fin m → WordMap m)
    (k : Fin m) (b : Bool) :
    ∃ A : LetterMap m, Thin γ A ∧ lengthSq (onSkeleton (update B k (lifted m b))) ≤
      charge c b m * exp (η * (m:ℝ)^2) * lengthSq (onSkeleton (update B k (tensor A))) := by
  obtain ⟨A,ha,he⟩ := h b (slice B k)
  rw [slice_sum,slice_sum,mul_left_comm] at he
  exact ⟨A,ha,le_of_mul_le_mul_left he (Nat.cast_pos.mpr Fintype.card_pos)⟩

def mixed (b : Fin m → Bool) (s : Finset (Fin m)) (A : Maps m) (i : Fin m) :=
  if i ∈ s then tensor (A i) else lifted m (b i)

theorem compress_set [NeZero m] (h : Compressible c γ η m) (b : Fin m → Bool)
    (s : Finset (Fin m)) :
    ∃ A : Maps m, (∀ i ∈ s, Thin γ (A i)) ∧
      lengthSq (onSkeleton (fun i ↦ lifted m (b i))) ≤
        (∏ i ∈ s, charge c (b i) m * exp (η * (m:ℝ)^2)) *
        lengthSq (onSkeleton (mixed b s A)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by unfold mixed; simp⟩
  | @insert k s hk ih =>
    obtain ⟨A,ha,he⟩ := ih
    obtain ⟨D,hd,ht⟩ := compress_one h (mixed b s A) k (b k)
    refine ⟨update A k D,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rwa [update_self]
      rw [update_of_ne (show i ≠ k from fun h ↦ hk (h ▸ hi))]
      exact ha _ hi
    have hx : update (mixed b s A) k (lifted m (b k)) = mixed b s A := by
      rw [Function.update_eq_iff]
      exact ⟨by simp [mixed,hk],fun _ _ ↦ rfl⟩
    have hy : update (mixed b s A) k (tensor D) = mixed b (insert k s) (update A k D) := by
      funext i
      by_cases hi : i = k
      · subst i; simp [mixed]
      simp [mixed,hi]
    rw [hx,hy] at ht
    rw [prod_insert hk,mul_comm (_ * exp _),mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left ht
      (prod_nonneg fun _ _ ↦ mul_nonneg (charge_pos _ _ _).le (exp_pos _).le))

theorem compress_grid [NeZero m] (h : Compressible c γ η m) (b : Fin m → Bool) :
    ∃ A : Maps m, (∀ i, Thin γ (A i)) ∧ lengthSq (onSkeleton (fun i ↦ lifted m (b i))) ≤
      discount c m ^ (exposed b).card * (volume m ^ m)^2 * exp (η * (m:ℝ)^3) *
        lengthSq (onSkeleton (fun i ↦ tensor (A i))) := by
  obtain ⟨A,ha,he⟩ := compress_set h b univ
  refine ⟨A,fun i ↦ ha i (mem_univ _),?_⟩
  have hd : ∏ i, saving c (b i) m = discount c m ^ (exposed b).card := by
    rw [exposed,← prod_const,prod_filter]
    rfl
  unfold mixed at he
  simp only [mem_univ,ite_true,prod_mul_distrib,charge,hd,prod_const,card_univ,
    Fintype.card_fin,pow_right_comm (volume m) 2,← exp_nat_mul] at he
  rwa [show (m:ℝ) * (η * (m:ℝ)^2) = η * (m:ℝ)^3 by ring] at he

theorem sector_norm (b : Fin m → Bool) :
    sector b = (volume m ^ m)⁻¹ * ((skeletonCount m:ℝ)⁻¹)^2 *
      lengthSq (onSkeleton fun i ↦ lifted m (b i)) := by
  let f (x : Labels m) := ∑ w : Skeleton m, ∏ i, part m (b i) (x i) (w.val i)
  let e (x : Labels m) : Grid m := fun i ↦ (x i).val
  have hi : Function.Injective e :=
    fun _ _ he ↦ funext fun i ↦ Subtype.ext (congrFun he i)
  have he : ∑ x, (f x)^2 = lengthSq (onSkeleton fun i ↦ lifted m (b i)) := by
    apply Fintype.sum_of_injective e hi
    · intro x hx
      have hn : ¬∀ i, Balanced (x i) := fun h ↦ hx ⟨fun i ↦ ⟨x i,h i⟩,rfl⟩
      obtain ⟨i,hi⟩ := not_forall.mp hn
      have hz : onSkeleton (fun i ↦ lifted m (b i)) x = 0 :=
        sum_eq_zero fun w _ ↦ prod_eq_zero (mem_univ i) (lifted_zero _ hi _)
      simp [hz]
    intro x
    have hx : onSkeleton (fun i ↦ lifted m (b i)) (e x) = ↑(f x) := by
      simp [onSkeleton,e,lifted_apply,f]
    simp [hx]
  rw [← he,sector,rowCost,rms_sq]
  simp only [rowTensor,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,NNRat.cast_pow,mul_pow,← Finset.mul_sum,mul_assoc]
  rfl

end
end
end Sudoku.Compression
