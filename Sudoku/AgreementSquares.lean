module

public import Sudoku.Agreement

/-! # Agreement moments as sums of squares over all (even unbalanced) requests -/

namespace Sudoku.Network.Agreement
@[expose] public section
open Finset SymbolAction Letters Function
open scoped Classical
noncomputable section
variable {m : ℕ}

def request (S : Positions m) (w : Word m) (y : X m) :=
  ∏ k ∈ S, g (y.val k) (w k)

theorem g_square (a b : Fin m) : ∑ c, g a c * g b c = m * g a b := by
  simp only [g,apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_zero,sub_mul,mul_sub,one_mul,mul_one,
    ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  by_cases h : a = b <;> simp [h,Ne.symm]

theorem request_square (d : Fin m) (S : Positions m) (y z : X m) :
    ∑ w ∈ cube d S, request S w y * request S w z = (m : ℝ)^S.card * tests S y z := by
  induction S using Finset.induction_on with
  | empty => simp [cube_empty,request,tests]
  | @insert i S hi ih =>
    have hr (w : Word m) (a : Fin m) (x : X m) :
        request (insert i S) (update w i a) x = g (x.val i) a * request S w x := by
      rw [request,prod_insert hi,update_self]
      congr 1
      apply prod_congr rfl
      intro j hj
      simp only [update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj))]
    rw [cube_sum hi]
    simp only [hr,mul_mul_mul_comm (g _ _) (request _ _ _) (g _ _),← sum_mul,g_square,
      ← mul_sum,ih,card_insert_of_notMem hi,pow_succ,tests,prod_insert hi]
    ring

def response (S : Positions m) (x : X m) (w : Word m) :=
  ∑ y, K x y * request S w y

theorem response_square (d : Fin m) (x : X m) (S : Positions m) :
    ∑ w ∈ cube d S, response S x w ^ 2 = (m : ℝ)^S.card * moment x S := by
  simp only [response,sq,sum_mul,mul_sum,moment,avg]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [mul_mul_mul_comm (K _ _) (request _ _ _) (K _ _),← mul_sum,request_square]
  have he : tests S z y = tests S y z := by
    apply prod_congr rfl
    intro k _
    simp only [g,eq_comm (a := z.val k)]
  rw [he]
  ring

theorem moment_nonneg (d : Fin m) (x : X m) (S : Positions m) : 0 ≤ moment x S := by
  have := Fin.pos d
  apply nonneg_of_mul_nonneg_right _ (show 0 < (m : ℝ)^S.card by positivity)
  rw [← response_square d]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem all_step (d : Fin m) (x : X m) (S : Positions m) :
    ∑ j ∈ Sᶜ, moment x (insert j S) ≤
      ∑ j ∈ S, (2 * moment x S + moment x (S.erase j)) := by
  rw [← sum_fiberwise Sᶜ x.val,← sum_fiberwise S x.val]
  apply sum_le_sum
  intro r _
  have h₁ : (Sᶜ.filter fun j ↦ x.val j = r) = block x r \ S := by
    ext; simp [block,and_comm]
  have h₂ : (S.filter fun j ↦ x.val j = r) = block x r ∩ S := by
    ext; simp [block,and_comm]
  rw [h₁,h₂]
  by_cases h : (block x r \ S).Nonempty
  · obtain ⟨i,hi⟩ := h
    exact (block_step hi).le
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  exact sum_nonneg fun j _ ↦ add_nonneg (mul_nonneg (by norm_num) (moment_nonneg d x S))
    (moment_nonneg d x _)

end
end
end Sudoku.Network.Agreement
