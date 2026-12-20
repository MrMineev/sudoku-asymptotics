module

public import Sudoku.LetterControl

/-! # A permanent estimate saving every pending letter

Expand a linked column at its pivot before treating any unlinked column.
The envelope of the original matrix pays for every deletion.
-/

namespace Sudoku.Network.Plan
@[expose] public section
open Finset
noncomputable section
variable {n : ℕ} {w h K : ℝ}

def constant (K : ℝ) := 8*K^2

private theorem one_le_constant (hk : 1 ≤ K) : 1 ≤ constant K := by
  unfold constant
  nlinarith

private def Bound (w h K : ℝ) (n : ℕ) := ∀ {P : Plan n} {A B : Square ℂ n},
  P.Control A B w h K 0 → ‖B.permanent‖ ≤ Sudoku.envelope w A * P.cost (constant K)

private theorem after_hit (ih : Bound w h K n)
    {P : Plan (n+1)} {A B : Square ℂ (n+1)}
    (s : P.Control A B w h K 1) (r l : Fin (n+1)) :
    w * ‖(minor B r l).permanent‖ ≤
      Sudoku.envelope w A * P.cost (constant K) * (P.fee h r l / P.rate h l) := by
  have hc := one_le_constant s.large
  have t := s.second r l
  have hd := (P.drop r l).cost_pos (by linarith : 0 < constant K)
    (fun j ↦ s.low.trans_le (t.floor j))
  apply (mul_le_mul_of_nonneg_left (ih t) s.pos.le).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (envelope_minor w A r l) hd.le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.drop_bound hc s.low s.high s.floor r l)
    (envelope_nonneg _ _)

private theorem first_minor (ih : Bound w h K n)
    {P : Plan (n+1)} {A B : Square ℂ (n+1)}
    (s : P.Control A B w h K 0) (i j : Fin (n+1)) (hj : j ∈ P.marks) :
    w * ‖(minor B i j).permanent‖ ≤
      Sudoku.envelope w A * (P.drop i j).cost (constant K) := by
  have t := s.first i j hj (by norm_num : (0 : ℝ) ≤ 1)
  apply (mul_le_mul_of_nonneg_left (ih t) s.pos.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (envelope_minor _ _ _ _)
    ((P.drop i j).cost_pos (lt_of_lt_of_le zero_lt_one (one_le_constant s.large))
      (fun l ↦ s.low.trans_le (t.floor l))).le

private theorem plain (ih : Bound w h K n)
    {P : Plan (n+1)} {A B : Square ℂ (n+1)}
    (s : P.Control A B w h K 0) (j : Fin (n+1)) (hj : j ∈ P.marks)
    (he : ∀ i l, ¬ P.link i l) :
    ‖B.permanent‖ ≤ Sudoku.envelope w A * P.cost (constant K) := by
  have hc := one_le_constant s.large
  have hp := P.cost_pos (by linarith : 0 < constant K) (fun k ↦ s.low.trans_le (s.floor k))
  let M := Sudoku.envelope w A * P.cost (constant K)
  have hm : 0 ≤ M := mul_nonneg (envelope_nonneg _ _) hp.le
  have hu (i) : w * constant K * ‖(minor B i j).permanent‖ ≤ M := by
    have hn : ¬ P.Hit i j := fun ⟨l,_,hl⟩ ↦ he i l hl
    unfold M
    rw [drop_free P _ hn,price_free _ (fun r ↦ he r j),ite_eq_left hj,
      mul_comm w,mul_assoc,mul_left_comm (Sudoku.envelope w A)]
    exact mul_le_mul_of_nonneg_left (first_minor ih s i j hj) (by linarith)
  apply le_of_mul_le_mul_left _ (mul_pos s.pos (by linarith : 0 < constant K))
  rw [expand_column B j]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_pos s.pos
    (by linarith : 0 < constant K)).le).trans
  rw [mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right ((s.change.2 j hj).trans
    (show K*w ≤ w*constant K by
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (by unfold constant; nlinarith [s.large]) s.pos.le)) hm)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

private theorem linked (ih : Bound w h K n) (ih' : Bound w h K (n+1))
    {P : Plan (n+2)} {A B : Square ℂ (n+2)}
    (s : P.Control A B w h K 0) {y j : Fin (n+2)} (e : P.link y j) :
    ‖B.permanent‖ ≤ Sudoku.envelope w A * P.cost (constant K) := by
  have t := s.first y j (P.marked e) (le_refl 1)
  let Q := P.drop y j
  let M := Sudoku.envelope w A * Q.cost (constant K)
  have hw := s.pos
  have hk := s.large
  have hg := s.low.trans_le (s.floor j)
  have hc := one_le_constant hk
  have hm : 0 ≤ M := mul_nonneg (envelope_nonneg _ _)
    (Q.cost_pos (by linarith : 0 < constant K) (fun k ↦ t.low.trans_le (t.floor k))).le
  have h₁ : w^2 * (‖∑ z, B z j‖ * ‖(minor B y j).permanent‖) ≤
      K*w^2*P.gain j * M := by
    have ha : ‖∑ z, B z j‖ ≤ K*w*P.gain j := by
      linarith [s.margin e,Nat.cast_nonneg (α := ℝ) P.marks.card]
    calc
      _ = w * ‖∑ z, B z j‖ * (w * ‖(minor B y j).permanent‖) := by ring
      _ ≤ w * (K*w*P.gain j) * M := mul_le_mul (mul_le_mul_of_nonneg_left ha hw.le)
        (first_minor ih' s y j (P.marked e)) (by positivity) (by positivity)
      _ = _ := by ring
  have h₂ (r l : Fin (n+1)) :
      w^2 * ‖(minor (minor B y j) r l).permanent‖ ≤
        (Q.fee h r l / Q.rate h l) * M := by
    have hf := div_pos (Q.fee_pos s.low r l) (Q.rate_pos s.low l)
    rw [sq,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (after_hit ih t r l) hw.le).trans
    have hq := Q.cost_pos (by linarith : 0 < constant K) (fun k ↦ t.low.trans_le (t.floor k))
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (envelope_minor w A y j) hq.le) hf.le)
    exact le_of_eq (by unfold Q; ring)
  have hn : ¬ P.Hit y j := fun ⟨_,ne,hl⟩ ↦ ne (P.row hl e)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < w^2)
  apply (mul_le_mul_of_nonneg_left (letter_bound B y j) (sq_nonneg w)).trans
  rw [mul_add]
  apply le_trans (add_le_add h₁ (le_refl _))
  have hv := mul_le_mul_of_nonneg_right (s.variation_bound e) hm
  apply le_trans _ (show K*w^2*P.gain j*M + 7*K^2*w^2*P.gain j*M ≤
      w^2 * (Sudoku.envelope w A * P.cost (constant K)) by
    rw [drop_free P _ hn,price_link _ e]
    have hs := mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith)
      (by positivity : 0 ≤ w^2*P.gain j*M)
    unfold M Q constant at *
    linarith)
  apply add_le_add le_rfl
  apply le_trans _ hv
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro r _
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (s.off e _ (skip_ne y r))) (sq_nonneg w)).trans
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro l _
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₂ r l) (norm_nonneg _)

private theorem empty {P : Plan n} {A B : Square ℂ n} (s : P.Control A B w h K 0)
    (he : P.marks = ∅) :
    ‖B.permanent‖ ≤ Sudoku.envelope w A * P.cost (constant K) := by
  have hb : B = A := Matrix.ext fun i j ↦ s.change.1 j (by simp [he]) i
  have hf (i j) : ¬ P.link i j := fun e ↦ (by simpa [he] using P.marked e)
  simpa [hb,cost,price_free _ (fun i ↦ hf i _),he] using norm_le_envelope w A

private theorem all_bound (w h K : ℝ) (n : ℕ) : Bound w h K n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro P A B s
    exact empty s (Subsingleton.elim _ _)
  | one =>
    intro P A B s
    rcases P.marks.eq_empty_or_nonempty with he | ⟨j,hj⟩
    · exact empty s he
    have hi : ‖B.permanent‖ ≤ Sudoku.envelope w A * P.price (constant K) j := by
      have hm : w ≤ Sudoku.envelope w A := by
        have hv := mul_le_mul_of_nonneg_left (norm_le_envelope w (minor A j j)) s.pos.le
        simpa [Matrix.permanent_isEmpty] using hv.trans (envelope_minor w A j j)
      have hk := s.large
      have he : K ≤ constant K := by unfold constant; nlinarith
      have h1 : ‖B.permanent‖ ≤ w * P.price (constant K) j := by
        have hp : ‖B.permanent‖ = ‖B j j‖ := by
          have : j = 0 := Subsingleton.elim _ _
          simp [Matrix.permanent,this]
        rw [hp]
        by_cases h : ∃ i, P.link i j
        · obtain ⟨i,hi⟩ := h
          have hu := s.margin hi
          rw [Fintype.sum_unique,show (default : Fin 1) = j from Subsingleton.elim _ _] at hu
          rw [price_link _ hi]
          have hg := s.low.trans_le (s.floor j)
          have ha := mul_le_mul_of_nonneg_right he (mul_pos s.pos hg).le
          linarith [Nat.cast_nonneg (α := ℝ) P.marks.card]
        have hu := s.change.2 j hj
        rw [Fintype.sum_unique,show (default : Fin 1) = j from Subsingleton.elim _ _] at hu
        rw [price_free _ (not_exists.mp h),ite_eq_left hj,mul_comm]
        exact hu.trans (mul_le_mul_of_nonneg_right he s.pos.le)
      have hn := (P.rate_pos s.low j).trans_le
        (P.rate_le_price (one_le_constant hk) s.low s.high s.floor j)
      exact h1.trans (mul_le_mul_of_nonneg_right hm hn.le)
    rw [cost,Fintype.prod_unique,show (default : Fin 1) = j from Subsingleton.elim _ _]
    exact hi
  | more n ih ih' =>
    intro P A B s
    rcases P.marks.eq_empty_or_nonempty with he | ⟨j,hj⟩
    · exact empty s he
    by_cases ha : ∃ i l, P.link i l
    · obtain ⟨i,l,hl⟩ := ha
      exact linked ih ih' s hl
    exact plain ih' s j hj (fun i l hl ↦ ha ⟨i,l,hl⟩)

theorem Control.permanent {P : Plan n} {A B : Square ℂ n} (s : P.Control A B w h K 0) :
    ‖B.permanent‖ ≤ Sudoku.envelope w A * P.cost (constant K) :=
  all_bound w h K n s

end
end
end Sudoku.Network.Plan
