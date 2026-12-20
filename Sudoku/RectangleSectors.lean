module

public import Sudoku.RectangleSpectrum

/-! # Spectral sectors of a partial stack, without completing it -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Network Network.Masking SymbolAction Finset Function Matrix
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ} {c : ℝ} {ι : Type} [Fintype ι]

abbrev Channels (m k : ℕ) := Fin k → Kernel m
abbrev Marks (m k : ℕ) := Fin k → Positions m

def tensor (f : Placement m h) (A : Channels m k) :=
  stackTensor f fun i w j ↦ A i j w

def cost (f : Placement m h) (A : Channels m k) := rms (tensor f A)^2

theorem slice (f : Placement m h) (A : Channels m k) (i : Fin k) (x : Fin k → X m) :
    ∃ v : X m → ℝ, ∀ M : Kernel m, ∀ j,
      tensor f (update A i M) (update x i j) = (M *ᵥ v) j := by
  let g := fun z : ColumnSample m k h ↦ sampleDensity f z *
    ∏ l ∈ univ.erase i, A l (x l) (z.2 l)
  refine ⟨fun w ↦ 𝔼 z : ColumnSample m k h, if z.2 i = w then g z else 0,?_⟩
  intro M j
  simp only [mulVec,dotProduct,mul_expect]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro z _
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [update_self,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,g]
  rw [mul_left_comm]
  apply congrArg (M j (z.2 i) * ·)
  apply congrArg (sampleDensity f z * ·)
  exact prod_congr rfl fun l hl ↦ by
    rw [update_of_ne (mem_erase.mp hl).1,update_of_ne (mem_erase.mp hl).1]

theorem replace (f : Placement m h) (A : Channels m k) (i : Fin k)
    {B : ι → Kernel m} (hb : Dominates (A i) B) :
    cost f A ≤ ∑ o, cost f (update A i (B o)) := by
  have := words_nonempty m
  have he (C : Channels m k) : cost f C =
      𝔼 x, 𝔼 j, tensor f C (update x i j)^2 := by
    rw [cost,rms_sq,resample i (fun x ↦ tensor f C x^2)]
  simp only [he]
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  obtain ⟨v,hv⟩ := slice f A i x
  have hx (j) : tensor f A (update x i j) = (A i *ᵥ v) j := by
    simpa using hv (A i) j
  simp only [hx,hv,expect_univ,NNRat.smul_def,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [dotProduct,← sq] using hb v

theorem dominate [Nonempty ι] (f : Placement m h) (A : Channels m k)
    (B : Fin k → ι → Kernel m) (hb : ∀ i, Dominates (A i) (B i)) :
    cost f A ≤ ∑ p : Fin k → ι, cost f (fun i ↦ B i (p i)) := by
  let C (S : Finset (Fin k)) (p : Fin k → ι) : Channels m k :=
    fun i ↦ if i ∈ S then B i (p i) else A i
  have step (S : Finset (Fin k)) :
      cost f A ≤ (Fintype.card ι : ℝ)^S.card * 𝔼 p, cost f (C S p) := by
    induction S using Finset.induction_on with
    | empty => simp [C]
    | @insert i S hi ih =>
      have he (p : Fin k → ι) (o : ι) :
          C (insert i S) (update p i o) = update (C S p) i (B i o) := by
        funext j
        by_cases h : j = i <;> simp [C,h]
      apply ih.trans
      rw [card_insert_of_notMem hi,pow_succ,mul_assoc,
        ← resample i (fun p ↦ cost f (C (insert i S) p))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_expect]
      apply expect_le_expect
      intro p _
      simp only [he,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
        mul_inv_cancel_left₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)) : (0:ℝ) < _).ne']
      exact replace f _ i (by simpa [C,hi] using hb i)
  have hc : (Fintype.card ι : ℝ)^k ≠ 0 := by positivity
  simpa only [C,mem_univ,ite_true,card_univ,Fintype.card_fin,expect_univ,NNRat.smul_def,
    NNRat.cast_inv,NNRat.cast_natCast,Fintype.card_fun,Nat.cast_pow,NNRat.cast_pow,
    mul_inv_cancel_left₀ hc]
    using step univ

def block (f : Placement m h) (b : Fin k → Bool) := cost f fun i ↦ part m (b i)

theorem blocks (k : ℕ) (f : Placement m h) :
    rms (stackTensor f (stackRoot m k))^2 ≤ ∑ b : Fin k → Bool, block f b := by
  have he : stackRoot m k = fun _ w j ↦ rootMatrix m j w := by
    funext i w j
    exact congrArg (1 + ·) (polar_symm false w j)
  rw [he]
  exact dominate f (fun _ ↦ rootMatrix m) (fun _ ↦ part m) (fun _ v ↦ (split_norm v).le)

def testMatrix (c : ℝ) (b : Bool) (S : Positions m) : Kernel m :=
  if b then if S = ∅ then probe c none else 0 else probe c (some S)

theorem test_dominates (hc : Hybrid c m) (b : Bool) :
    Dominates (part m b) (testMatrix c b) := by
  intro v
  apply (hc b v).trans_eq
  cases b
  · simp [Fintype.sum_option,testMatrix,probe_apply]
  · simp only [Fintype.sum_option,Option.isNone_none,Option.isNone_some,Bool.false_eq_true,
      ite_false,ite_true,sum_const_zero,add_zero]
    rw [sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp [testMatrix,probe_apply]
    intro S _ hs
    simp [testMatrix,hs]

def probeCost (c : ℝ) (f : Placement m h) (b : Fin k → Bool) (p : Marks m k) :=
  cost f fun i ↦ testMatrix c (b i) (p i)

theorem block_bound (hc : Hybrid c m) (f : Placement m h) (b : Fin k → Bool) :
    block f b ≤ ∑ p, probeCost c f b p :=
  dominate f _ (fun i ↦ testMatrix c (b i)) (fun i ↦ test_dominates hc (b i))

def read (f : Placement m h) (p : Marks m k) :=
  stackTensor f fun i ↦ component (p i)

theorem light_probe (c : ℝ) (f : Placement m h) (p : Marks m k) :
    probeCost c f (fun _ ↦ false) p = if ∀ i, Light (p i) then rms (read f p)^2 else 0 := by
  split
  · rename_i hl
    have he (i) (w j : X m) :
        testMatrix c false (p i) j w = component (p i) w j := by
      simp only [testMatrix,Bool.false_eq_true,ite_false,probe,ite_eq_left (hl i),
        Matrix.mul_apply,rootMatrix,of_apply,component,mulVec,dotProduct]
      exact sum_congr rfl fun t _ ↦ congrArg (_ * ·) (congrArg (1 + ·) (polar_symm false t w))
    simp only [probeCost,cost,tensor,he,read]
  rename_i hl
  push Not at hl
  obtain ⟨i,hi⟩ := hl
  have he (x : Fin k → X m) (z : ColumnSample m k h) :
      ∏ j, testMatrix c false (p j) (x j) (z.2 j) = 0 :=
    prod_eq_zero (mem_univ i) (by simp [testMatrix,probe,hi])
  simp [probeCost,cost,tensor,stackTensor,he,rms]

end
end
end Sudoku.Rect.Stack
