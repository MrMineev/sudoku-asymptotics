module

public import Sudoku.AgreementSquares

/-! # Uniform bounds for every degree by averaging over the original word -/

namespace Sudoku.Network.Agreement
@[expose] public section
open Finset SymbolAction Equiv Real
open scoped Classical
noncomputable section
variable {m : ℕ} {S : Positions m} {i j : Symbol m}

def mass (S : Positions m) := ∑ x, moment x S

theorem mass_swap (hi : i ∉ S) (hj : j ∉ S) :
    mass (insert i S) = mass (insert j S) := by
  let σ := swap i j
  have he (y z : X m) : tests S (act σ y) (act σ z) = tests S y z := by
    apply prod_congr rfl
    intro k hk
    change g (y.val (swap i j k)) (z.val (swap i j k)) = _
    rw [swap_apply_of_ne_of_ne (show k ≠ i from fun h ↦ hi (h ▸ hk))
      (show k ≠ j from fun h ↦ hj (h ▸ hk))]
  have ht (y z : X m) :
      tests (insert i S) (act σ y) (act σ z) = tests (insert j S) y z := by
    have hu (x : X m) : (act σ x).val i = x.val j := by
      change x.val (swap i j i) = _
      simp
    unfold tests at *
    rw [prod_insert hi,prod_insert hj,hu,hu,he]
  unfold mass moment avg
  refine Fintype.sum_equiv (act σ).symm _ _ ?_
  intro x
  refine Fintype.sum_equiv (act σ).symm _ _ ?_
  intro y
  refine Fintype.sum_equiv (act σ).symm _ _ ?_
  intro z
  simpa using (show K (act σ ((act σ).symm x)) (act σ ((act σ).symm y)) *
      K (act σ ((act σ).symm x)) (act σ ((act σ).symm z)) *
      tests (insert i S) (act σ ((act σ).symm y)) (act σ ((act σ).symm z)) =
      _ from by rw [kernel_act,kernel_act,ht])

theorem mass_step (d : Fin m) (hi : i ∉ S) :
    ((m^2 - S.card : ℕ) : ℝ) * mass (insert i S) ≤
      ∑ j ∈ S, (2 * mass S + mass (S.erase j)) := by
  have h := sum_le_sum (s := univ) fun x _ ↦ all_step d x S
  rw [sum_comm, sum_comm (s := univ) (t := S)] at h
  have he : ∑ j ∈ Sᶜ, mass (insert j S) = ∑ _j ∈ Sᶜ, mass (insert i S) :=
    sum_congr rfl fun j hj ↦ mass_swap (mem_compl.mp hj) hi
  rw [sum_const,card_compl,nsmul_eq_mul,show Fintype.card (Symbol m) = m^2 by simp [Symbol]] at he
  rw [← he]
  simpa only [mass,sum_add_distrib,← mul_sum] using h

def weighted (S : Positions m) := ((m^2).descFactorial S.card : ℝ) * mass S

theorem weighted_step (d : Fin m) (hi : i ∉ S) :
    weighted (insert i S) ≤
      ∑ j ∈ S, (2 * weighted S + (m : ℝ)^2 * weighted (S.erase j)) := by
  rw [weighted,card_insert_of_notMem hi,Nat.descFactorial_succ,Nat.cast_mul,
    mul_comm _ (Nat.cast (Nat.descFactorial _ _)),mul_assoc]
  apply (mul_le_mul_of_nonneg_left (mass_step d hi) (Nat.cast_nonneg _)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [mul_add,mul_left_comm,weighted,weighted]
  apply add_le_add le_rfl
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ ↦ moment_nonneg d x _)
  have hs : S.card = (S.erase j).card + 1 := by
    rw [card_erase_add_one hj]
  rw [hs,Nat.descFactorial_succ,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (m^2) (S.erase j).card)
    (Nat.cast_nonneg _)

theorem weighted_bound (d : Fin m) (S : Positions m) {R : ℝ}
    (hr : 0 ≤ R) (ht : (S.card : ℝ) ≤ R^2) (hm : R ≤ m) :
    weighted S ≤ Fintype.card (X m) * (3 * m * R)^S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain rfl | ⟨i,hi⟩ := eq_empty_or_nonempty S
    · simp [weighted,mass,moment,avg,tests,← mul_sum,sum_K]
    let T := S.erase i
    have he : insert i T = S := insert_erase hi
    have hu : T ⊂ S := erase_ssubset hi
    have ht' : (T.card : ℝ) ≤ R^2 :=
      (Nat.cast_le.mpr (card_le_card hu.1)).trans ht
    have hw := weighted_step d (show i ∉ T from notMem_erase _ _)
    rw [he] at hw
    apply hw.trans
    have hs : S.card = T.card + 1 := (card_erase_add_one hi).symm
    rw [hs]
    obtain h | ⟨j,hj⟩ := eq_empty_or_nonempty T
    · rw [h,sum_empty]; positivity
    let B := 3 * (m : ℝ) * R
    let C := (Fintype.card (X m) : ℝ)
    have hB : 0 ≤ B := by unfold B; positivity
    have hC : 0 ≤ C := Nat.cast_nonneg _
    apply le_trans (b := ∑ _k ∈ T, (2 * (C * B^T.card) + (m : ℝ)^2 * (C * B^(T.card-1))))
    · apply sum_le_sum
      intro k hk
      apply add_le_add (mul_le_mul_of_nonneg_left (ih T hu ht') (by norm_num))
      rw [← card_erase_of_mem hk]
      exact mul_le_mul_of_nonneg_left (ih _ ((erase_ssubset hk).trans hu)
        ((Nat.cast_le.mpr (card_le_card (erase_subset k T))).trans ht')) (sq_nonneg _)
    rw [sum_const,nsmul_eq_mul]
    have hc : (T.card : ℝ) * (2 * B + (m : ℝ)^2) ≤ B^2 := by
      apply (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 2 * B + (m : ℝ)^2)).trans
      unfold B
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) * R^2 by positivity)
        (show 0 ≤ (m : ℝ) - R from sub_nonneg.mpr hm),sq_nonneg ((m : ℝ)*R)]
    have hb : B^T.card = B^(T.card-1) * B := by
      rw [← pow_succ,Nat.sub_add_cancel (card_pos.mpr ⟨j,hj⟩)]
    change _ ≤ C * B^(T.card+1)
    rw [pow_succ (n := T.card),hb]
    convert mul_le_mul_of_nonneg_right hc (show 0 ≤ C * B^(T.card-1) by positivity) using 1 <;> ring

theorem mass_bound (d : Fin m) (S : Positions m) :
    mass S ≤ Fintype.card (X m) * (3 * exp 1 * √S.card / m)^S.card := by
  have hm := Fin.pos d
  have ht : √(S.card : ℝ) ≤ (m : ℝ) :=
    sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast positions_le S⟩
  have hw := weighted_bound d S (sqrt_nonneg _) (sq_sqrt (Nat.cast_nonneg _)).ge ht
  have hl := Letters.falling_lower (positions_le S)
  push_cast at hl
  apply le_of_mul_le_mul_right _ (show 0 < ((m : ℝ)^2)^S.card by positivity)
  apply (mul_le_mul_of_nonneg_left hl (sum_nonneg fun x _ ↦ moment_nonneg d x S)).trans
  rw [← mul_assoc,mul_comm (∑ x, moment x S)]
  apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ exp 1 ^ S.card)).trans
  rw [mul_assoc,mul_assoc (Fintype.card (X m) : ℝ) _ (((m : ℝ)^2)^S.card),← mul_pow,← mul_pow]
  exact le_of_eq (by congr 2; field_simp)

end
end
end Sudoku.Network.Agreement
