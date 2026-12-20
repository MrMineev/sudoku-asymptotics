module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases

/-! # A finite tensor network with no loops

All factors are functions of the same independent edge labels. Eliminating
one edge by Cauchy–Schwarz replaces each incident factor by its conditional
root mean square, without changing its global norm.
-/

namespace Sudoku.Network
@[expose] public section
open Finset Function Real
open scoped BigOperators
noncomputable section
variable {I J V : Type} [DecidableEq I] [DecidableEq V]

section
variable [Fintype J]

def rms (f : J → ℝ) := √(𝔼 j, f j ^ 2)

theorem rms_nonneg (f : J → ℝ) : 0 ≤ rms f := sqrt_nonneg _

theorem rms_sq (f : J → ℝ) : rms f ^ 2 = 𝔼 j, f j ^ 2 :=
  sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] theorem rms_const [Nonempty J] (a : ℝ) : rms (fun _ : J ↦ a) = |a| := by
  simp [rms,sqrt_sq_eq_abs]

theorem abs_mean_le (f : J → ℝ) : |𝔼 x, f x| ≤ 𝔼 x, |f x| := by
  apply abs_le.mpr
  rw [← expect_neg_distrib]
  exact ⟨expect_le_expect fun _ _ ↦ neg_abs_le _,expect_le_expect fun _ _ ↦ le_abs_self _⟩

theorem pair_le (f g : J → ℝ) : |𝔼 j, f j * g j| ≤ rms f * rms g := by
  apply le_of_sq_le_sq _ (mul_nonneg (rms_nonneg _) (rms_nonneg _))
  rw [sq_abs,mul_pow,rms_sq,rms_sq]
  exact expect_mul_sq_le_sq_mul_sq _ _ _

variable [Nonempty J]

private theorem two_le (T : Finset V) (f : V → J → ℝ) (ht : T.card ≤ 2) :
    |𝔼 j, ∏ i ∈ T, f i j| ≤ ∏ i ∈ T, rms (f i) := by
  interval_cases h : T.card
  · simp [card_eq_zero.mp h]
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simpa using pair_le (f i) (fun _ ↦ 1)
  · obtain ⟨i,k,hik,rfl⟩ := card_eq_two.mp h
    simpa [hik] using pair_le (f i) (f k)

theorem one_variable (T : Finset V) (f : V → J → ℝ)
    (h : ∃ U : Finset V, U.card ≤ 2 ∧ ∀ i ∈ T, i ∉ U → ∀ j k, f i j = f i k) :
    |𝔼 j, ∏ i ∈ T, f i j| ≤ ∏ i ∈ T, rms (f i) := by
  obtain ⟨U,hu,h⟩ := h
  let j₀ := Classical.arbitrary J
  have he (j : J) : ∏ i ∈ T, f i j =
      (∏ i ∈ T ∩ U, f i j) * ∏ i ∈ T \ U, f i j₀ := by
    rw [← prod_inter_mul_prod_sdiff T U]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi ↦
      h i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 j j₀)
  simp_rw [he]
  rw [← expect_mul,abs_mul,abs_prod,← prod_inter_mul_prod_sdiff T U]
  apply mul_le_mul (two_le _ f ((card_le_card inter_subset_right).trans hu)) _
    (prod_nonneg fun _ _ ↦ abs_nonneg _) (prod_nonneg fun _ _ ↦ rms_nonneg _)
  apply le_of_eq
  apply prod_congr rfl
  intro i hi
  rw [show f i = fun _ ↦ f i j₀ from
    funext fun j ↦ h i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 j j₀,rms_const]

end

abbrev Tensor (I J : Type) := (I → J) → ℝ

def Free (f : Tensor I J) (e : I) : Prop := ∀ x j, f (update x e j) = f x

theorem Free.piece {f : Tensor I J} {s : Finset I} (h : ∀ e ∈ s, Free f e)
    (x y : I → J) : f (s.piecewise x y) = f y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [piecewise_insert,h i (mem_insert_self _ _) _ _,ih (fun e he ↦ h e (mem_insert_of_mem he))]

variable [Fintype I] [Fintype J] [Nonempty J]

theorem resample (e : I) (f : Tensor I J) :
    (𝔼 x, 𝔼 j, f (update x e j)) = 𝔼 x, f x := by
  let p (z : (I → J) × J) := (update z.1 e z.2,z.1 e)
  have hp : Involutive p := by intro z; simp [p,update_idem]
  conv_rhs => arg 2; ext x; rw [← Fintype.expect_const (ι := J) (f x)]
  rw [← expect_product',← expect_product',univ_product_univ]
  exact Fintype.expect_bijective p hp.bijective _ _ (fun _ ↦ rfl)

def step (e : I) (f : Tensor I J) : Tensor I J := fun x ↦ rms fun j ↦ f (update x e j)

theorem rms_step (e : I) (f : Tensor I J) : rms (step e f) = rms f := by
  unfold rms
  simp only [step,rms_sq]
  rw [resample e (fun x ↦ f x ^ 2)]

omit [Fintype I] [Nonempty J] in
theorem free_step {e i : I} {f : Tensor I J} (h : i = e ∨ Free f i) :
    Free (step e f) i := by
  intro x j
  by_cases he : i = e
  · simp [he,step,update_idem]
  simp only [step,update_comm he,(h.resolve_left he) _ _]

theorem network (T : Finset V) (f : V → Tensor I J)
    (h : ∀ e, ∃ U : Finset V, U.card ≤ 2 ∧ ∀ i ∈ T, i ∉ U → Free (f i) e) :
    |𝔼 x, ∏ i ∈ T, f i x| ≤ ∏ i ∈ T, rms (f i) := by
  suffices ∀ s : Finset I, (∀ e ∉ s, ∀ i ∈ T, Free (f i) e) →
      |𝔼 x, ∏ i ∈ T, f i x| ≤ ∏ i ∈ T, rms (f i) from this univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing f with
  | empty =>
    intro hs
    let x := Classical.arbitrary (I → J)
    have hc (i) (hi : i ∈ T) : f i = fun _ ↦ f i x := by
      ext y
      simpa using Free.piece (s := univ) (fun e _ ↦ hs e (notMem_empty _) i hi) y x
    have hp (y) : ∏ i ∈ T, f i y = ∏ i ∈ T, f i x :=
      prod_congr rfl fun i hi ↦ congrFun (hc i hi) y
    have he : (∏ i ∈ T, rms (f i)) = ∏ i ∈ T, |f i x| :=
      prod_congr rfl fun i hi ↦ by rw [hc i hi,rms_const]
    simp only [hp,Fintype.expect_const,abs_prod,he,le_refl]
  | @insert e s he ih =>
    intro hs
    let g (i) := step e (f i)
    have hg (k) : ∃ U : Finset V, U.card ≤ 2 ∧ ∀ i ∈ T, i ∉ U → Free (g i) k := by
      obtain ⟨U,hu,hk⟩ := h k
      exact ⟨U,hu,fun i hi hn ↦ free_step (.inr (hk i hi hn))⟩
    have hf (k) (hk : k ∉ s) (i) (hi : i ∈ T) : Free (g i) k :=
      free_step (or_iff_not_imp_left.mpr fun hn ↦ hs k (by simp [hn,hk]) i hi)
    rw [← resample e (fun x ↦ ∏ i ∈ T, f i x)]
    apply (abs_mean_le _).trans
    calc
      _ ≤ 𝔼 x, ∏ i ∈ T, g i x := by
        apply expect_le_expect
        intro x _
        apply one_variable T (fun i j ↦ f i (update x e j))
        obtain ⟨U,hu,hk⟩ := h e
        exact ⟨U,hu,fun i hi hn j k ↦ (hk i hi hn x j).trans (hk i hi hn x k).symm⟩
      _ ≤ _ := (le_abs_self _).trans (by simpa only [g,rms_step] using ih g hg hf)

end
end
end Sudoku.Network
