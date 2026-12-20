module

public import Sudoku.RectangleMany
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging the loss of a unique request over unfinished-box orders -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Real Equiv
open scoped Classical BigOperators
noncomputable section
variable {m h k : ℕ} {f : Placement m h} {s : Symbol m}

def levy (f : Placement m h) (s : Symbol m) (I : Finset (Fin m)) (v : Fin m → Fin m) :=
  if ∃ i ∈ I, ¬ permits f s (v i) then 1 + (m:ℝ) else 1

theorem levy_one (f : Placement m h) (s : Symbol m) (I : Finset (Fin m)) (v : Fin m → Fin m) :
    1 ≤ levy f s I v := by unfold levy; split <;> simp

theorem levy_single (f : Placement m h) (s : Symbol m) {I : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ I) (v : Fin m → Fin m) :
    penalty f s (v i) ≤ levy f s I v := by
  unfold penalty
  split
  · exact levy_one ..
  next he => rw [levy,ite_eq_left (show ∃ j ∈ I, ¬ permits f s (v j) from ⟨i,hi,he⟩)]

theorem restricted_le (f : Placement m h) (s : Symbol m) (I : Finset (Fin m))
    (v : Fin m → Fin m) {W : Fin m → ℝ} (hw : ∀ y, 0 ≤ W y)
    (hl : ∀ y, 1 ≤ W y * (1+m)) :
    soloProduct (restricted (alphabet f s) W) I v ≤ soloProduct W I v * levy f s I v := by
  have eq (j) (hj : permits f s (v j)) : restricted (alphabet f s) W (v j) = W (v j) :=
    ite_eq_left ((alphabet_range f s _).mpr hj)
  by_cases h : ∃ i ∈ solos I v, ¬ permits f s (v i)
  · obtain ⟨i,hi,hf⟩ := h
    have he (j) (hj : j ∈ (solos I v).erase i) :
        restricted (alphabet f s) W (v j) = W (v j) := by
      apply eq
      by_contra hg
      have ht : v j = v i := by
        unfold permits at hg hf
        push Not at hg hf
        obtain ⟨p,hp,hp'⟩ := hg
        obtain ⟨q,hq,hq'⟩ := hf
        rw [hp',hq']
        exact congrArg Prod.snd (f.injective (hp.trans hq.symm))
      exact (mem_erase.mp hj).1 ((mem_filter.mp hi).2 j
        (mem_filter.mp (mem_erase.mp hj).2).1 ht)
    unfold soloProduct
    rw [← prod_erase_mul _ _ hi,← prod_erase_mul _ (fun j ↦ W (v j)) hi,
      prod_congr rfl he,mul_assoc,restricted,ite_eq_right (mt (alphabet_range f s _).mp hf),
      levy,ite_eq_left (show ∃ j ∈ I, ¬ permits f s (v j) from ⟨i,(mem_filter.mp hi).1,hf⟩)]
    exact mul_le_mul_of_nonneg_left (hl _) (prod_nonneg fun _ _ ↦ hw _)
  apply le_trans _ (le_mul_of_one_le_right (solo_nonneg hw _ _) (levy_one ..))
  exact le_of_eq (prod_congr rfl fun j hj ↦ eq j (by by_contra hn; exact h ⟨j,hj,hn⟩))

def markedSymbols (q : Mask m) := univ.filter fun s ↦ (Network.active q s).Nonempty

theorem marked_count (q : Mask m) : (markedSymbols q).card ≤ markCount q := by
  rw [← sum_active,← sum_const_nat (s := markedSymbols q) (m := 1)
    (f := fun _ ↦ 1) (by simp) |>.trans (Nat.mul_one _)]
  exact (sum_le_sum fun _ hs ↦ card_pos.mpr (mem_filter.mp hs).2).trans
    (sum_le_sum_of_subset (subset_univ _))

def normalizedLevy (f : Placement m h) (s : Symbol m) (I : Finset (Fin m))
    (v : Fin m → Fin m) := levy f s I v / 2^I.card

def colourCost (I : Finset (Fin m)) (v : Fin m → Fin m) (y : Fin m) :=
  (1 + if y ∈ I.image v then (m:ℝ) else 0) / 2^I.card

theorem colour_total (I : Finset (Fin m)) (v : Fin m → Fin m) :
    ∑ y, colourCost I v y ≤ (m:ℝ)*1 := by
  unfold colourCost
  rw [← sum_div,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,div_le_iff₀ (by positivity)]
  have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) I.card
  rw [mul_one,one_add_one_eq_two] at ht
  have hc : ((I.image v).card:ℝ) ≤ I.card := Nat.cast_le.mpr card_image_le
  linarith [mul_le_mul_of_nonneg_right ((add_le_add le_rfl hc).trans ht) (Nat.cast_nonneg m)]

theorem levy_orders (f : Placement m h) (q : Mask m) (v : Symbol m → Fin m → Fin m) :
    (𝔼 σ : BoxOrder m h, ∏ s, levy (permuted f σ) s (Network.active q s) (v s)) ≤
      (exp 1 * 2)^markCount q := by
  let I := Network.active q
  let S := markedSymbols q
  let R (r : Fin h) := univ.filter fun c ↦ f (r,c) ∈ S
  let W (r : Fin h) (c : Fin m) := colourCost (I (f (r,c))) (v (f (r,c)))
  have he (σ : BoxOrder m h) :
      (∏ s, levy (permuted f σ) s (I s) (v s)) ≤
        (∏ r, ∏ c ∈ R r, W r c ((σ r).symm c)) * 2^markCount q := by
    rw [← div_le_iff₀ (by positivity),← sum_active,← prod_pow_eq_pow_sum,← prod_div_distrib]
    let g (s) := normalizedLevy (permuted f σ) s (I s) (v s)
    change (∏ s, g s) ≤ _
    rw [← prod_subset (subset_univ S) (f := g) (by
      intro s _ hs
      have ht : I s = ∅ := not_nonempty_iff_eq_empty.mp
        (fun h ↦ hs (mem_filter.mpr ⟨mem_univ _,h⟩))
      simp [g,normalizedLevy,levy,ht])]
    let G s := if s ∈ Set.range f then g s else 1
    apply le_trans (b := ∏ s ∈ S, G s)
    · unfold G
      apply prod_le_prod₀ (fun s _ ↦ div_nonneg (zero_le_one.trans (levy_one ..)) (by positivity))
      intro s _
      split
      · exact le_rfl
      next hs =>
        have ht (j) : permits (permuted f σ) s j :=
          fun p hp _ ↦ hs ⟨(p.1,σ p.1 p.2),hp⟩
        simp only [levy,ht,not_true_eq_false,and_false,exists_false,
          ite_false,div_le_iff₀ (by positivity : (0:ℝ) < 2^(I s).card),one_mul]
        exact one_le_pow₀ (by norm_num)
    rw [← prod_preimage f S f.injective.injOn G (by intro i _ hi; exact ite_eq_right hi)]
    have ht : S.preimage f f.injective.injOn =
        univ.filter (fun p ↦ f p ∈ S) := by ext; simp
    rw [ht,prod_filter,Fintype.prod_prod_type]
    simp only [R,prod_filter,G,Set.mem_range_self,ite_true]
    apply le_of_eq
    apply prod_congr rfl
    intro r _
    apply prod_congr rfl
    intro c _
    have hp (j) : permits (permuted f σ) (f (r,c)) j ↔ j ≠ (σ r).symm c := by
      constructor
      · intro h
        exact h (r,(σ r).symm c) (by simp [permuted])
      rintro h ⟨a,b⟩ hab
      obtain ⟨rfl,hb⟩ := Prod.mk.inj (f.injective hab)
      simpa [← hb] using h
    simp only [g,normalizedLevy,levy,hp,ne_eq,not_not,W,colourCost,mem_image]
    split_ifs <;> simp
  have hn : ∑ r, (R r).card ≤ markCount q := by
    have ht : (univ.filter fun p ↦ f p ∈ S) = S.preimage f f.injective.injOn := by ext; simp
    have hh := (congrArg Finset.card ht).trans (card_preimage S f f.injective.injOn)
    rw [card_filter,Fintype.sum_prod_type] at hh
    simp only [R,card_filter]
    exact hh.trans_le ((card_filter_le _ _).trans (marked_count q))
  apply (expect_le_expect (fun σ _ ↦ he σ)).trans
  rw [← expect_mul,← prod_mean (fun r (a : Perm (Fin m)) ↦ ∏ c ∈ R r, W r c (a.symm c)),
    mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (pow_le_pow_right₀ (by linarith [add_one_le_exp 1] : 1 ≤ exp 1) hn)
  rw [← prod_pow_eq_pow_sum]
  have hw (r c y) : 0 ≤ W r c y := by unfold W colourCost; split <;> positivity
  apply prod_le_prod₀ (fun _ _ ↦ expect_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ hw _ _ _)
  intro r _
  simpa only [mul_one] using colour_row (R r) _ (hw r) zero_le_one
    (fun _ _ ↦ colour_total _ _)

end
end
end Sudoku.Rect.Stack
