module

public import Sudoku.Rectangle
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-! # A permanent bound with a reserve for parallel edges

Average all column expansions. Deleting a row of relative mass `s`
costs at most `s exp(1-s)` after paying for the deleted column.
-/

namespace Sudoku.Matching
@[expose] public section
open Matrix Finset Real
noncomputable section
variable {n : ℕ} {δ : ℝ}

theorem prod_skip (i : Fin (n+1)) (f : Fin (n+1) → ℝ) :
    ∏ k, f k = f i * ∏ r, f (skip i r) := by
  rw [← Equiv.prod_comp (Equiv.swap 0 i) f, Fin.prod_univ_succ, Equiv.swap_apply_left]
  rfl

private theorem deletion (a D : Fin (n+1) → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hd : ∀ j, 0 < D j) (hle : ∀ j, a j ≤ D j)
    (hδ : ∀ j, a j ≤ δ * D j) :
    ∑ j, a j * ∏ k, (exp (δ-1) * (D (skip j k) - a (skip j k))) ≤
      ∏ j, (exp (δ-1) * D j) := by
  let b := fun j ↦ a j / D j
  let s := ∑ j, b j
  let P := ∏ j, (exp (δ-1) * D j)
  have hp : 0 ≤ P := prod_nonneg fun j _ ↦ mul_nonneg (exp_pos _).le (hd j).le
  calc
    _ ≤ ∑ j, b j * exp (1-s) * P := by
      apply sum_le_sum
      intro j _
      have he : 1 ≤ exp (δ-1) * exp (1-s) * (∏ k, exp (b (skip j k))) := by
        rw [← exp_sum,← exp_add,← exp_add,one_le_exp_iff]
        have hb : b j ≤ δ := (div_le_iff₀ (hd j)).mpr (hδ j)
        unfold s
        rw [sum_skip j b]
        linarith
      let g := fun i ↦ exp (δ-1) * D i
      calc
        _ ≤ a j * ∏ k, (g (skip j k) * exp (-b (skip j k))) := by
          apply mul_le_mul_of_nonneg_left _ (ha j)
          apply prod_le_prod₀ (fun k _ ↦ mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hle _)))
          intro k _
          let i := skip j k
          unfold g
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (-b i)) (hd i).le)
          have := hd i
          unfold b
          field_simp
          exact le_of_eq (by ring)
        _ ≤ _ := by
          have hs : 0 ≤ a j * ∏ k, (g (skip j k) * exp (-b (skip j k))) :=
            mul_nonneg (ha j) (prod_nonneg fun k _ ↦ mul_nonneg
              (mul_nonneg (exp_pos _).le (hd _).le) (exp_pos _).le)
          apply (le_mul_of_one_le_right hs he).trans
          change _ ≤ b j * exp (1-s) * ∏ i, g i
          rw [prod_skip j g,prod_mul_distrib,← exp_sum,← exp_sum,sum_neg_distrib,exp_neg]
          unfold g b
          have := hd j
          field_simp
          exact le_of_eq (by ring)
    _ = s * exp (1-s) * P := by rw [← sum_mul,← sum_mul]
    _ ≤ P := by
      apply mul_le_of_le_one_left hp
      rw [← neg_sub,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
      simpa using add_one_le_exp (s-1)

theorem shifted (A : Square ℝ n) (D : Fin n → ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (hd : ∀ j, ∑ i, A i j < D j)
    (hδ : ∀ i j, A i j ≤ δ * (D j - ∑ r, A r j)) (hpos : 0 ≤ δ) :
    A.permanent ≤ ∏ j, (exp (δ-1) * D j) := by
  induction n with
  | zero => simp [Matrix.permanent]
  | succ n ih =>
    have hs (j) : 0 ≤ ∑ i, A i j := sum_nonneg fun i _ ↦ ha i j
    have hd' (j) := (hs j).trans_lt (hd j)
    have hle (i j) : A i j < D j :=
      (single_le_sum (f := fun r ↦ A r j) (fun r _ ↦ ha r j) (mem_univ i)).trans_lt (hd j)
    have hm (i j : Fin (n+1)) (k : Fin n) :
        ∑ r, minor A i j r k = (∑ r, A r (skip j k)) - A i (skip j k) := by
      rw [sum_skip i,add_sub_cancel_left]
      rfl
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Fin (n+1)) by simp; positivity)
    rw [← nsmul_eq_mul,← card_univ,← sum_const,← nsmul_eq_mul,← sum_const]
    rw [sum_congr (s₂ := univ) rfl (fun j _ ↦ expand_column A j)]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    apply le_trans _ (deletion (A i) D (ha i) hd' (fun j ↦ (hle i j).le)
      (fun j ↦ (hδ i j).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (hs j)) hpos)))
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (ha i j)
    apply ih (minor A i j) (fun k ↦ D (skip j k) - A i (skip j k))
      (fun r c ↦ ha _ _)
    · intro k
      rw [hm]
      exact sub_lt_sub_right (hd _) _
    · intro r k
      rw [hm,sub_sub_sub_cancel_right]
      exact hδ (skip i r) (skip j k)

end
end
end Sudoku.Matching
