module

public import Sudoku.RectangleSectors
import Mathlib.Tactic.Linarith

/-! # The one-word estimate uses the same marked tests as the full stack -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Network Network.Masking SymbolAction Finset Function Matrix
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ} {c : ℝ}

def emptyMask (m k : ℕ) : Marks m k := fun _ ↦ ∅
def singleMask (i : Fin k) (S : Positions m) := update (emptyMask m k) i S
def singleHigh (i : Fin k) := update (fun _ ↦ false) i true
def flat (m k : ℕ) : Channels m k := fun _ ↦ Matrix.of fun _ _ ↦ 1

theorem zero_probe (c : ℝ) :
    testMatrix c false (∅ : Positions m) = Matrix.of fun _ _ ↦ 1 := by
  have hl : Light (∅ : Positions m) := by simp [Light]
  ext x w
  simp only [testMatrix,Bool.false_eq_true,ite_false,probe,ite_eq_left hl,
    Matrix.mul_apply,rootMatrix,of_apply]
  conv_rhs => rw [← Pinning.component_empty w x]
  exact sum_congr rfl fun t _ ↦ congrArg (_ * ·) (congrArg (1 + ·) (polar_symm false t w))

theorem flat_cost (hf : Feasible m k h) (f : Placement m h) :
    cost f (flat m k) = 1 := by
  have := words_nonempty m
  simp [cost,tensor,flat,stackTensor,rms,sample_mean hf]

theorem leaf_cost (hf : Feasible m k h) (f : Placement m h) (i : Fin k) :
    cost f (update (flat m k) i (rootMatrix m)) = 1 + rms (marginal f {i})^2 := by
  have := words_nonempty m
  let A := update (flat m k) i (rootMatrix m)
  have hp (x : Fin k → X m) (z : ColumnSample m k h) :
      ∏ j, A j (x j) (z.2 j) = 1 + polar m false (z.2 i) (x i) := by
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · simp [A,rootMatrix,polar_symm false (x i)]
    exact fun j _ hj ↦ by simp [A,hj,flat]
  have ha (x) : tensor f A x = 1 + marginal f {i} x := by
    simp only [tensor,stackTensor,hp,mul_add,mul_one,expect_add_distrib,sample_mean hf,
      marginal,prod_singleton]
  have hz : (𝔼 x, marginal f {i} x) = 0 := by
    simp only [marginal,prod_singleton]
    rw [expect_comm]
    apply expect_eq_zero
    intro z _
    rw [← mul_expect,← resample i (fun x ↦ polar m false (z.2 i) (x i))]
    have he : (𝔼 t, polar m false (z.2 i) t) = 0 := by
      rw [expect_univ,(polar_feature m false).centred,smul_zero]
    simp [he]
  change rms (tensor f A)^2 = _
  simp only [rms_sq,ha,add_sq,expect_add_distrib,← mul_expect,hz,Fintype.expect_const,
    one_pow,mul_zero,add_zero]

def leafSum (f : Placement m h) (i : Fin k) :=
  ∑ S ∈ (univ : Finset (Positions m)).erase ∅ with Light S, rms (read f (singleMask i S))^2

theorem leaf_bound (hc : Hybrid c m) (hf : Feasible m k h) (f : Placement m h) (i : Fin k) :
    rms (marginal f {i})^2 ≤ leafSum f i + probeCost c f (singleHigh i) (emptyMask m k) := by
  let A := update (flat m k) i (rootMatrix m)
  have hd : Dominates (A i) (probe c) := by
    intro v
    rw [show A i = rootMatrix m from update_self ..,split_norm,Fintype.sum_bool]
    have ht := add_le_add (hc true v) (hc false v)
    rw [← sum_add_distrib] at ht
    apply ht.trans_eq
    apply sum_congr rfl
    intro o _
    cases o <;> simp [probe_apply]
  have hb := replace f A i hd
  have he (S : Positions m) : update A i (probe c (some S)) =
      fun j ↦ testMatrix c false (singleMask i S j) := by
    funext j
    by_cases hj : j = i
    · simp [hj,singleMask,testMatrix]
    simp only [A,update_of_ne hj,singleMask,emptyMask,zero_probe]
    rfl
  have hn : update A i (probe c none) =
      fun j ↦ testMatrix c (singleHigh i j) (emptyMask m k j) := by
    funext j
    by_cases hj : j = i
    · simp [hj,singleHigh,emptyMask,testMatrix]
    simp only [A,update_of_ne hj,singleHigh,emptyMask,zero_probe]
    rfl
  have hs (S : Positions m) : (∀ j, Light (singleMask i S j)) ↔ Light S := by
    constructor
    · intro h
      simpa [singleMask] using h i
    intro h j
    by_cases hj : j = i
    · simpa [hj,singleMask] using h
    simp [singleMask,hj,emptyMask,Light]
  have hu (S : Positions m) : cost f (update A i (probe c (some S))) =
      if Light S then rms (read f (singleMask i S))^2 else 0 := by
    rw [he,← probeCost,light_probe]
    simp only [hs]
  have hz : cost f (update A i (probe c (some ∅))) = 1 := by
    rw [he,show singleMask i (∅ : Positions m) = emptyMask m k from
      update_eq_self i (emptyMask m k)]
    simp only [emptyMask,zero_probe]
    exact flat_cost hf f
  rw [Fintype.sum_option,← sum_erase_add _ _ (mem_univ ∅),hz,hn,← probeCost,
    show cost f A = _ from leaf_cost hf f i] at hb
  simp only [hu] at hb
  unfold leafSum
  rw [sum_filter]
  linarith

def lightSum (k : ℕ) (f : Placement m h) :=
  ∑ p ∈ (univ : Finset (Marks m k)).erase (emptyMask m k) with ∀ i, Light (p i),
    rms (read f p)^2

def highSum (k : ℕ) (f : Placement m h) :=
  ∑ b ∈ (univ : Finset (Fin k → Bool)).erase (fun _ ↦ false), block f b

theorem stack_bound (hc : Hybrid c m) (hf : Feasible m k h) (f : Placement m h) :
    rms (stackTensor f (stackRoot m k))^2 ≤ 1 + (lightSum k f + highSum k f) := by
  apply (blocks k f).trans
  rw [← sum_erase_add _ _ (mem_univ (fun _ ↦ false))]
  have he : probeCost c f (fun _ ↦ false) (emptyMask m k) = 1 := by
    simp only [probeCost,emptyMask,zero_probe]
    exact flat_cost hf f
  have hb := block_bound hc f (fun _ : Fin k ↦ false)
  rw [← sum_erase_add _ _ (mem_univ (emptyMask m k)),he] at hb
  simp only [light_probe] at hb
  unfold highSum lightSum
  rw [sum_filter]
  linarith

end
end
end Sudoku.Rect.Stack
