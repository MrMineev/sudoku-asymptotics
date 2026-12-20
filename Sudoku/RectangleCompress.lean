module

public import Sudoku.RectangleThinFourier
public import Sudoku.RowCompression

/-! # Apply the compression inequality to the recorded rows of an admissible stack -/

namespace Sudoku.Rect.ThinStack
@[expose] public section
open Compression Network Network.Masking Matrix Finset Real
open Function (update update_self update_of_ne)
open scoped Classical
noncomputable section
variable {m k h : ℕ} {c γ η : ℝ}

def slice (f : Placement m h) (B : Fin k → WordMap m) (j : Fin k) (x : Grid m k) (y : Word m) :=
  ∑ w : {v : Fin k → X m // Admissible f v}, if (w.val j).val = y then
    ∏ i ∈ univ.erase j, B i (x i) (w.val i).val else 0

theorem slice_apply (f : Placement m h) (B : Fin k → WordMap m) (j : Fin k)
    (x : Grid m k) (A : WordMap m) (y : Word m) :
    (A *ᵥ slice f B j x) y = onStack f (update B j A) (update x j y) := by
  simp only [slice,mulVec,dotProduct,Finset.mul_sum,onStack]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← mul_prod_erase _ _ (mem_univ j),update_self,update_self]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  exact congrArg (_ * ·) (prod_congr rfl fun i hi ↦ by
    rw [update_of_ne (mem_erase.mp hi).1,update_of_ne (mem_erase.mp hi).1])

theorem slice_sum (f : Placement m h) (B : Fin k → WordMap m) (j : Fin k) (A : WordMap m) :
    ∑ x, Compression.mass (A *ᵥ slice f B j x) =
      (Fintype.card (Word m):ℝ) * lengthSq (onStack f (update B j A)) := by
  let p (z : Grid m k × Word m) := (update z.1 j z.2,z.1 j)
  have hp : Function.Involutive p := by intro z; simp [p,Function.update_idem]
  let g (x : Grid m k) := ‖onStack f (update B j A) x‖^2
  have he := Fintype.sum_bijective p hp.bijective (fun z ↦ g (p z).1)
    (fun z ↦ g z.1) (fun _ ↦ rfl)
  simpa only [Fintype.sum_prod_type,p,g,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,
    mass_length,lengthSq,slice_apply] using he

theorem compress_one [NeZero m] (hc : Compressible c γ η m) (f : Placement m h)
    (B : Fin k → WordMap m) (j : Fin k) (b : Bool) :
    ∃ A : LetterMap m, Thin γ A ∧ lengthSq (onStack f (update B j (lifted m b))) ≤
      charge c b m * exp (η * (m:ℝ)^2) * lengthSq (onStack f (update B j (tensor A))) := by
  obtain ⟨A,ha,he⟩ := hc b (slice f B j)
  rw [slice_sum,slice_sum,mul_left_comm] at he
  exact ⟨A,ha,le_of_mul_le_mul_left he (Nat.cast_pos.mpr Fintype.card_pos)⟩

def mixed (b : Fin k → Bool) (s : Finset (Fin k)) (A : Maps m k) (i : Fin k) :=
  if i ∈ s then tensor (A i) else lifted m (b i)

theorem compress_set [NeZero m] (hc : Compressible c γ η m) (f : Placement m h)
    (b : Fin k → Bool) (s : Finset (Fin k)) :
    ∃ A : Maps m k, (∀ i ∈ s, Thin γ (A i)) ∧
      lengthSq (onStack f (fun i ↦ lifted m (b i))) ≤
        (∏ i ∈ s, charge c (b i) m * exp (η * (m:ℝ)^2)) *
        lengthSq (onStack f (mixed b s A)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by unfold mixed; simp⟩
  | @insert j s hj ih =>
    obtain ⟨A,ha,he⟩ := ih
    obtain ⟨D,hd,ht⟩ := compress_one hc f (mixed b s A) j (b j)
    refine ⟨update A j D,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rwa [update_self]
      rw [update_of_ne (show i ≠ j from fun h ↦ hj (h ▸ hi))]
      exact ha _ hi
    have hx : update (mixed b s A) j (lifted m (b j)) = mixed b s A := by
      rw [Function.update_eq_iff]
      exact ⟨by simp [mixed,hj],fun _ _ ↦ rfl⟩
    have hy : update (mixed b s A) j (tensor D) = mixed b (insert j s) (update A j D) := by
      funext i
      by_cases hi : i = j
      · subst i; simp [mixed]
      simp [mixed,hi]
    rw [hx,hy] at ht
    rw [prod_insert hj,mul_comm (_ * exp _),mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left ht
      (prod_nonneg fun _ _ ↦ mul_nonneg (charge_pos _ _ _).le (exp_pos _).le))

theorem compress_grid [NeZero m] (hc : Compressible c γ η m) (f : Placement m h)
    (b : Fin k → Bool) :
    ∃ A : Maps m k, (∀ i, Thin γ (A i)) ∧ lengthSq (onStack f (fun i ↦ lifted m (b i))) ≤
      discount c m ^ (Stack.pinned b).card * (Compression.volume m ^ k)^2 *
        exp (k * (η * (m:ℝ)^2)) * lengthSq (onStack f (fun i ↦ tensor (A i))) := by
  obtain ⟨A,ha,he⟩ := compress_set hc f b univ
  refine ⟨A,fun i ↦ ha i (mem_univ _),?_⟩
  have hd : ∏ i, saving c (b i) m = discount c m ^ (Stack.pinned b).card := by
    rw [Stack.pinned,← prod_const,prod_filter]
    rfl
  unfold mixed at he
  simp only [mem_univ,ite_true,prod_mul_distrib,Compression.charge,hd,prod_const,card_univ,
    Fintype.card_fin,pow_right_comm (Compression.volume m) 2,← exp_nat_mul] at he
  exact he

end
end
end Sudoku.Rect.ThinStack
