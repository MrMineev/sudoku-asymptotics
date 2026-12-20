module

public import Sudoku.MatchingCost
import Mathlib.Tactic.FieldSimp

/-! # Exponential moments of parallel edges along a two-step walk -/

namespace Sudoku.Matching
@[expose] public section
open Equiv Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {R δ : ℝ} {x w z : X m}

def reward (R : ℝ) (f : Fin m → Fin m) : Square ℝ m :=
  .of fun i j ↦ if i = f j then R else 1

theorem reward_nn (hR : 1 ≤ R) (f : Fin m → Fin m) (i j) : 0 ≤ reward R f i j := by
  simp only [reward,Matrix.of_apply]
  split <;> linarith

theorem factorial_lower (n : ℕ) :
    ((n:ℝ) / exp 1)^n ≤ n.factorial := by
  have h := (div_le_iff₀ (show (0:ℝ) < n.factorial by positivity)).mp
    (pow_div_factorial_le_exp n (by positivity) n)
  rw [div_pow,div_le_iff₀' (by positivity),← exp_nat_mul,mul_one]
  exact h

theorem reward_bound (hδ : 0 < δ) (hR : 1 ≤ R)
    (hb : R + R / δ ≤ δ * m) (f : Fin m → Fin m) :
    (reward R f).permanent ≤ m.factorial * exp (2*δ)^m := by
  let D := fun _ : Fin m ↦ (m:ℝ) * exp δ
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hd (j) : R / δ ≤ D j - ∑ i, reward R f i j := by
    have h : ∑ i, reward R f i j ≤ (m:ℝ) + R := by
      calc
        _ ≤ ∑ i : Fin m, ((1:ℝ) + if i = f j then R else 0) := by
          apply sum_le_sum
          intro i _
          simp only [reward,Matrix.of_apply]
          split <;> linarith
        _ = _ := by simp [sum_add_distrib]
    unfold D
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp δ) (Nat.cast_nonneg (α := ℝ) m)]
  have ht (i j) : reward R f i j ≤ δ * (D j - ∑ r, reward R f r j) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hd j) hδ.le)
    rw [mul_div_cancel₀ _ hδ.ne']
    simp only [reward,Matrix.of_apply]
    split <;> linarith
  apply (shifted _ D (reward_nn hR f)
    (fun j ↦ sub_pos.mp ((div_pos hr hδ).trans_le (hd j))) ht hδ.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (factorial_lower m) (by positivity))
  simp only [D,prod_const,card_univ,Fintype.card_fin,← mul_pow]
  apply le_of_eq
  congr 1
  rw [div_eq_mul_inv,← exp_neg,mul_assoc,← exp_add,mul_left_comm,← exp_add]
  ring_nf

def walkPerm (h : Orthogonal x w) (z : {z // Orthogonal w z}) (c : Fin m) :
    Perm (Fin m) := pairing (x := x) (z := z.val)
      ⟨w,h,(orthogonal_comm _ _).mp z.property⟩ c

theorem walk_injective (h : Orthogonal x w) : Function.Injective (walkPerm h) := by
  intro y z he
  apply Subtype.ext
  apply Subtype.ext
  funext s
  have e : y.val.val ((boxOf h).symm (boxOf h s)) = z.val.val ((boxOf h).symm (boxOf h s)) :=
    DFunLike.congr_fun (congrFun he (w.val s)) (x.val s)
  rwa [Equiv.symm_apply_apply] at e

theorem walk_reward (h : Orthogonal x w) (z : {z // Orthogonal w z}) (j i : Fin m) :
    R ^ mult x z.val i j =
      ∏ c, (if walkPerm h z c j = i then R else 1) := by
  have e : mult x z.val i j = (univ.filter fun c ↦ walkPerm h z c j = i).card := by
    apply card_bij (fun s _ ↦ w.val s)
    · intro s hs
      obtain ⟨hj,hi⟩ := (mem_filter.mp hs).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change z.val.val ((boxOf h).symm (j,w.val s)) = _
      rw [← hj]
      exact (congrArg z.val.val ((boxOf h).symm_apply_apply s)).trans hi
    · intro s hs t ht he
      exact h.1 (Prod.ext ((mem_filter.mp hs).2.1.trans (mem_filter.mp ht).2.1.symm) he)
    · intro c hc
      have he := (boxOf h).apply_symm_apply (j,c)
      exact ⟨(boxOf h).symm (j,c),mem_filter.mpr
        ⟨mem_univ _,congrArg Prod.fst he,(mem_filter.mp hc).2⟩,congrArg Prod.snd he⟩
  rw [e,← prod_filter,prod_const]

theorem peak_le (hR : 1 ≤ R) (x z : X m) (j : Fin m) :
    R ^ peak x z j ≤ ∑ i, R ^ mult x z i j := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup univ (show (univ : Finset (Fin m)).Nonempty from
    ⟨j,mem_univ _⟩) (fun i ↦ mult x z i j)
  have hr := zero_le_one.trans hR
  unfold peak
  rw [he]
  exact single_le_sum (f := fun a ↦ R ^ mult x z a j) (fun _ _ ↦ by positivity) hi

theorem moment_bound (hδ : 0 < δ) (hR : 1 ≤ R)
    (hb : R + R / δ ≤ δ * m) (h : Orthogonal x w) :
    ∑ z : {z // Orthogonal w z}, moment R x z.val ≤
      (m:ℝ)^m * ((m.factorial:ℝ) * exp (2*δ)^m)^m := by
  have hr := zero_le_one.trans hR
  let F := fun (f : Fin m → Fin m) (p : Fin m → Perm (Fin m)) ↦
    ∏ c, ∏ j, reward R f (p c j) j
  have hf (f : Fin m → Fin m) :
      ∑ z : {z // Orthogonal w z}, F f (walkPerm h z) ≤
        ((m.factorial:ℝ) * exp (2*δ)^m)^m := by
    calc
      _ ≤ ∑ p, F f p := by
        rw [← sum_image (walk_injective h).injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ ↦ prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ reward_nn hR _ _ _)
      _ = (reward R f).permanent ^ m := by
        have e := Fintype.prod_sum (fun (_ : Fin m) (σ : Perm (Fin m)) ↦
          ∏ j, reward R f (σ j) j)
        simpa only [F,prod_const,card_univ,Fintype.card_fin,Matrix.permanent] using e.symm
      _ ≤ _ := pow_le_pow_left₀
        (sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ reward_nn hR _ _ _)
        (reward_bound hδ hR hb f) _
  calc
    _ ≤ ∑ z : {z // Orthogonal w z}, ∑ f, F f (walkPerm h z) := by
      apply sum_le_sum
      intro z _
      apply (prod_le_prod₀ (fun j _ ↦ pow_nonneg hr _) (fun j _ ↦ peak_le hR x z.val j)).trans
      rw [Fintype.prod_sum]
      apply sum_le_sum
      intro f _
      unfold F
      rw [prod_comm (f := fun c j ↦ reward R f (walkPerm h z c j) j)]
      exact le_of_eq (prod_congr rfl fun j _ ↦ walk_reward h z j (f j))
    _ ≤ _ := by
      rw [sum_comm]
      simpa [Fintype.card_fun] using sum_le_sum (s := univ) (fun f _ ↦ hf f)

end
end
end Sudoku.Matching
