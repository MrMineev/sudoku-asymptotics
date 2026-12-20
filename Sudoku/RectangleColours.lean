module

public import Sudoku.RectangleLow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint pointwise bounds from averaging forbidden letters without replacement -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Equiv
open scoped Classical BigOperators
noncomputable section
variable {m h k : ℕ}

theorem restriction_average (S : Finset (Fin m)) (g : (S ↪ Fin m) → ℝ) :
    (𝔼 σ : Perm (Fin m), g ((Function.Embedding.subtype (· ∈ S)).trans σ.toEmbedding)) =
      (∑ a, g a) / (m.descFactorial S.card:ℝ) := by
  have he := perm_average (Function.Embedding.subtype (· ∈ S)) (fun a ↦ (g a : ℂ))
  apply Complex.ofReal_injective
  simpa only [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,Fintype.card_perm,
    Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_natCast,Complex.ofReal_inv,Complex.ofReal_mul,
    div_eq_inv_mul] using he.symm

theorem restriction_sum (S : Finset (Fin m)) (W : Fin m → Fin m → ℝ)
    (hw : ∀ j y, 0 ≤ W j y) :
    ∑ a : S ↪ Fin m, ∏ j : S, W j (a j) ≤ ∏ j : S, ∑ y, W j y := by
  let t : (S ↪ Fin m) → (S → Fin m) := fun a ↦ a
  have ht : Function.Injective t := fun _ _ he ↦ Function.Embedding.ext (congrFun he)
  rw [Fintype.prod_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image t))
    (fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hw _ _))
  rw [sum_image ht.injOn]

theorem colour_row (S : Finset (Fin m)) (W : Fin m → Fin m → ℝ)
    (hw : ∀ j y, 0 ≤ W j y) {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ j ∈ S, ∑ y, W j y ≤ m * C) :
    (𝔼 σ : Perm (Fin m), ∏ j ∈ S, W j (σ.symm j)) ≤ (exp 1 * C)^S.card := by
  let g (a : S ↪ Fin m) := ∏ j : S, W j (a j)
  let b := Function.Embedding.subtype (· ∈ S)
  have he : (𝔼 σ : Perm (Fin m), ∏ j ∈ S, W j (σ.symm j)) =
      𝔼 σ : Perm (Fin m), g (b.trans σ.toEmbedding) := by
    rw [expect_univ,expect_univ]
    congr 1
    apply Fintype.sum_equiv (Equiv.inv _)
    intro σ
    exact prod_subtype S (fun _ ↦ Iff.rfl) (fun j ↦ W j (σ.symm j))
  have hn : S.card ≤ m := by simpa using S.card_le_univ
  have hd : (0:ℝ) < m.descFactorial S.card := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  rw [he,restriction_average,div_le_iff₀ hd]
  apply (restriction_sum S W hw).trans
  apply le_trans (b := ∏ _ : S, ((m:ℝ)*C))
  · exact prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ hw _ _) fun j _ ↦ hs _ j.property
  rw [prod_const,card_univ,Fintype.card_coe,mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_right (Letters.falling_lower hn) (pow_nonneg hc _)).trans_eq
    (by ring)

def penalty (f : Placement m h) (s : Symbol m) (j : Fin m) : ℝ :=
  if permits f s j then 1 else 1 + m

theorem penalty_nonneg (f : Placement m h) (s : Symbol m) (j : Fin m) :
    0 ≤ penalty f s j := by unfold penalty; split <;> positivity

theorem penalty_permuted (f : Placement m h) (σ : BoxOrder m h) (r : Fin h)
    (c j : Fin m) : penalty (permuted f σ) (f (r,c)) j =
      if j = (σ r).symm c then 1 + (m:ℝ) else 1 := by
  have he : permits (permuted f σ) (f (r,c)) j ↔ j ≠ (σ r).symm c := by
    constructor
    · intro h
      exact h (r,(σ r).symm c) (by simp [permuted])
    rintro h ⟨a,b⟩ hab
    obtain ⟨rfl,hb⟩ := Prod.mk.inj (f.injective hab)
    simpa [← hb] using h
  simp [penalty,he,ite_not]

theorem penalty_orders (f : Placement m h) (S : Finset (Symbol m))
    (j : Symbol m → Fin m) :
    (𝔼 σ : BoxOrder m h, ∏ s ∈ S, penalty (permuted f σ) s (j s)) ≤
      (exp 1 * 2)^S.card := by
  let R (r : Fin h) := univ.filter fun c ↦ f (r,c) ∈ S
  let W (r : Fin h) (c y : Fin m) := if j (f (r,c)) = y then 1 + (m:ℝ) else 1
  have he (σ : BoxOrder m h) :
      (∏ s ∈ S, penalty (permuted f σ) s (j s)) =
        ∏ r, ∏ c ∈ R r, W r c ((σ r).symm c) := by
    rw [← prod_preimage f S f.injective.injOn (fun s ↦ penalty (permuted f σ) s (j s))
      (by
        intro s _ hs
        exact ite_eq_left fun p hp ↦ (hs ⟨(p.1,σ p.1 p.2),hp⟩).elim)]
    have ht : S.preimage f f.injective.injOn = univ.filter (fun p ↦ f p ∈ S) := by
      ext; simp
    rw [ht,prod_filter,Fintype.prod_prod_type]
    simp only [R,prod_filter,penalty_permuted,W]
  have hn : ∑ r, (R r).card ≤ S.card := by
    have ht : (univ.filter fun p ↦ f p ∈ S) = S.preimage f f.injective.injOn := by
      ext; simp
    have hh := (congrArg Finset.card ht).trans (card_preimage S f f.injective.injOn)
    rw [card_filter,Fintype.sum_prod_type] at hh
    simp only [R,card_filter]
    exact hh.trans_le (card_filter_le _ _)
  simp_rw [he]
  rw [← prod_mean (fun r (a : Perm (Fin m)) ↦ ∏ c ∈ R r, W r c (a.symm c))]
  apply le_trans _ (pow_le_pow_right₀ (by linarith [add_one_le_exp 1] :
    (1:ℝ) ≤ exp 1 * 2) hn)
  rw [← prod_pow_eq_pow_sum]
  have hw (r c y) : 0 ≤ W r c y := by unfold W; split <;> positivity
  apply prod_le_prod₀ (fun _ _ ↦ expect_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ hw _ _ _)
  intro r _
  apply colour_row _ _ (hw r) (by norm_num)
  intro c _
  simp only [W,show ∀ a b : Fin m, (if a = b then 1+(m:ℝ) else 1) =
    1 + if a = b then (m:ℝ) else 0 by intros; split <;> simp,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true]
  linarith

def markRatio (f : Placement m h) (z : Array m k) (c : Centre m k) (p : Marks m k)
    (y : Labels m k) (s : Symbol m) :=
  factor f s (modify z (insertions (fun _ ↦ false) y c p y s)) / factor f s z

theorem coefficient_bound (f : Placement m h) (z : Array m k) (c : Centre m k)
    (p : Marks m k) (y : Labels m k) (S : Finset (Symbol m)) (j : Symbol m → Fin m)
    (B : Symbol m → ℝ) (hb : ∀ s, 0 ≤ B s)
    (hs : ∀ (σ : BoxOrder m h) s, ‖markRatio (permuted f σ) z c p y s‖ ≤
      B s * if s ∈ S then penalty (permuted f σ) s (j s) else 1) :
    ‖coefficient f z c p y‖ ≤ (∏ s, B s) * (exp 1 * 2)^S.card := by
  rw [coefficient,norm_mul,norm_inv,Complex.norm_natCast]
  apply le_trans _ (mul_le_mul_of_nonneg_left (penalty_orders f S j) (prod_nonneg fun s _ ↦ hb s))
  rw [mul_expect,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro σ _
  rw [localRatio,norm_prod]
  apply (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun s _ ↦ hs σ s)).trans_eq
  rw [prod_mul_distrib,prod_ite_mem,univ_inter]

def SingleBound (f : Placement m h) (z : Array m k) (c : Centre m k) (D : ℝ) :=
  ∀ (σ : BoxOrder m h) (p : Marks m k) (y : Labels m k) (s : Symbol m) (i : Fin k),
    (∀ l, s ∈ p l ↔ l = i) →
    ‖markRatio (permuted f σ) z c p y s‖ ≤
      D / (m:ℝ)^2 * penalty (permuted f σ) s ((y i).val s)

theorem unmarked_ratio (f : Placement m h) (z : Array m k) (c : Centre m k)
    (p : Marks m k) (y : Labels m k) (s : Symbol m) (hs : ∀ i, s ∉ p i) :
    ‖markRatio f z c p y s‖ ≤ 1 := by
  have he : modify z (insertions (fun _ ↦ false) y c p y s) = z := by
    funext e; rcases e with ⟨_|i,j⟩ <;> simp [modify,insertions,hs]
  rw [markRatio,he]
  by_cases hn : factor f s z = 0 <;> simp [hn]

theorem SingleBound.leaf {f : Placement m h} {z : Array m k} {c : Centre m k} {D : ℝ}
    (h : SingleBound f z c D) (hd : 0 ≤ D) (i : Fin k) (S : SymbolAction.Positions m)
    (y : Labels m k) :
    ‖coefficient f z c (singleMask i S) y‖ ≤ (D / (m:ℝ)^2 * (exp 1 * 2))^S.card := by
  let B := fun s ↦ if s ∈ S then D / (m:ℝ)^2 else 1
  have hb (s) : 0 ≤ B s := by unfold B; split <;> positivity
  apply le_trans (b := (∏ s, B s) * (exp 1 * 2)^S.card)
  · apply coefficient_bound _ _ _ _ _ _ (y i).val _ hb
    intro σ s
    by_cases hs : s ∈ S
    · simp only [B,ite_eq_left hs]
      apply h
      intro l
      by_cases hl : l = i <;> simp [singleMask,hl,hs,emptyMask]
    simp only [B,ite_eq_right hs,mul_one]
    apply unmarked_ratio
    intro l
    by_cases hl : l = i <;> simp [singleMask,hl,hs,emptyMask]
  simp [B,prod_ite_mem,mul_pow,div_pow]

end
end
end Sudoku.Rect.Stack
