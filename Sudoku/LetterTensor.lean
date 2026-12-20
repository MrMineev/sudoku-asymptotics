module

public import Sudoku.LetterCube

/-! # Contraction over arbitrary families of symbols and replicas

For fixed values of all other symbols, each row supplies a vector to
the one-symbol inequality. Taking its square norm leaves a row function
of the remaining symbols, so the inequality iterates without loss.
-/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset Real Function
open scoped Classical
noncomputable section
variable {m : ℕ} {α : Type} [Fintype α] [DecidableEq α] {S : Finset α}
  {d : Fin m} {s : α} {I : α → Finset (Fin m)} {f : α → Fin m → ℝ}
  {B : α → ℝ} {R : Rows α m}

abbrev Grid (α : Type) (m : ℕ) := α → Fin m → Fin m

def score (I : α → Finset (Fin m)) (f : α → Fin m → ℝ)
    (S : Finset α) (v : Grid α m) := ∏ t ∈ S, soloProduct (f t) (I t) (v t)

def rowsValue (R : Rows α m) (v : Grid α m) := ∏ i, R i (fun t ↦ v t i)

def slice (R : Rows α m) (v : Grid α m) (s : α) : Table m :=
  fun i y ↦ R i (update (fun t ↦ v t i) s y)

omit [Fintype α] in
theorem slice_total (hs : s ∉ S) (v : Grid α m) (R : Rows α m)
    (I : α → Finset (Fin m)) (f : α → Fin m → ℝ) :
    ∑ y, score I f (insert s S) (update v s y) * rowsValue R (update v s y) =
      score I f S v * total (I s) (f s) (slice R v s) := by
  rw [total,mul_sum]
  apply sum_congr rfl
  intro y _
  have he : score I f (insert s S) (update v s y) =
      soloProduct (f s) (I s) y * score I f S v := by
    rw [score,prod_insert hs,update_self,score]
    congr 1
    apply prod_congr rfl
    intro t ht
    rw [update_of_ne (show t ≠ s from fun h ↦ hs (h ▸ ht))]
  have hr : rowsValue R (update v s y) = value (slice R v s) y := by
    apply prod_congr rfl
    intro i _
    unfold slice
    apply congrArg (R i)
    funext t
    by_cases h : t = s <;> simp [h]
  rw [he,hr,mul_comm _ (score I f S v),mul_assoc]

omit [Fintype α] in
theorem slice_bound (hs : s ∉ S) (v : Grid α m) (hf : ∀ t y, 0 ≤ f t y)
    (hR : ∀ i w, 0 ≤ R i w) (hp : Supported d I (insert s S) R)
    (hb : ((I s).card : ℝ) + ∑ y, (f s y)^2 ≤ B s) :
    ∑ y, score I f (insert s S) (update v s y) * rowsValue R (update v s y) ≤
      (2 * √(B s))^(I s).card *
        (score I f S v * rowsValue (fun i ↦ reduce s (R i)) v) := by
  have hn : ∀ i y, 0 ≤ slice R v s i y := fun i _ ↦ hR i _
  have he : bill (I s) (slice R v s) = rowsValue (fun i ↦ reduce s (R i)) v := by
    apply prod_congr rfl
    intro i _
    apply rate_size d _ _ _ (hn i)
    intro hi y hy
    exact hp s (mem_insert_self ..) i hi _ (by simpa using hy)
  rw [slice_total hs,mul_left_comm,← he]
  exact mul_le_mul_of_nonneg_left (contraction (hf s) hn hb)
    (prod_nonneg fun t _ ↦ solo_nonneg (hf t) _ _)

theorem tensor_cube (hf : ∀ t y, 0 ≤ f t y) (hR : ∀ i w, 0 ≤ R i w)
    (hp : Supported d I S R) (hb : ∀ t, ((I t).card : ℝ) + ∑ y, (f t y)^2 ≤ B t) :
    ∑ v ∈ cube (fun _ ↦ d) S, score I f S v * rowsValue R v ≤
      (∏ t ∈ S, (2 * √(B t))^(I t).card) * ∏ i, rowSize d S (R i) := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    simp [cube_empty,score,rowsValue,rowSize,Real.sqrt_sq (hR _ _)]
  | @insert s S hs ih =>
    rw [cube_sum hs,prod_insert hs,mul_assoc]
    apply (sum_le_sum fun v _ ↦ slice_bound hs v hf hR hp (hb s)).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hu := ih (R := fun i ↦ reduce s (R i)) (fun _ _ ↦ sqrt_nonneg _) (reduce_support hs hp)
    simp_rw [reduce_size hs] at hu
    exact hu

theorem tensor (hf : ∀ t y, 0 ≤ f t y) (hR : ∀ i w, 0 ≤ R i w)
    (hp : Supported d I univ R) (hb : ∀ t, ((I t).card : ℝ) + ∑ y, (f t y)^2 ≤ B t) :
    ∑ v : Grid α m, (∏ t, soloProduct (f t) (I t) (v t)) * (∏ i, R i (fun t ↦ v t i)) ≤
      (∏ t, (2 * √(B t))^(I t).card) * ∏ i, √(∑ w, (R i w)^2) := by
  simpa only [cube_univ,score,rowsValue,rowSize] using tensor_cube hf hR hp hb

end
end
end Sudoku.Network.Letters
