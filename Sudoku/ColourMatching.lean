module

public import Sudoku.ShiftedMatching
public import Sudoku.Kernel
import Mathlib.Data.Fintype.BigOperators

/-! # Common neighbours as ordered decompositions into labelled matchings -/

namespace Sudoku.Matching
@[expose] public section
open Finset Real Equiv
open scoped Classical
noncomputable section
variable {m : ℕ} {x z : X m}

abbrev Common (x z : X m) := {w : X m // Orthogonal x w ∧ Orthogonal z w}

def edge (w : Common x z) (c j : Fin m) := (boxOf w.property.1).symm (j,c)

theorem edge_spec (w : Common x z) (c j : Fin m) :
    x.val (edge w c j) = j ∧ w.val.val (edge w c j) = c := by
  have h := (boxOf w.property.1).apply_symm_apply (j,c)
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

def pairing (w : Common x z) (c : Fin m) : Perm (Fin m) :=
  Equiv.ofBijective (fun j ↦ z.val (edge w c j)) (Finite.injective_iff_bijective.mp (by
    intro i j h
    have he := w.property.2.1 (a₁ := edge w c i) (a₂ := edge w c j)
      (Prod.ext h ((edge_spec w c i).2.trans (edge_spec w c j).2.symm))
    exact (edge_spec w c i).1.symm.trans ((congrArg x.val he).trans (edge_spec w c j).1)))

def mult (x z : X m) (i j : Fin m) :=
  (univ.filter fun s ↦ x.val s = j ∧ z.val s = i).card

def available (w : Common x z) (S : Finset (Fin m)) (j : Fin m) :=
  S.image fun c ↦ edge w c j

def options (w : Common x z) (S : Finset (Fin m)) (i j : Fin m) :=
  (available w S j).filter fun s ↦ z.val s = i

def weights (w : Common x z) (S : Finset (Fin m)) : Square ℝ m :=
  .of fun i j ↦ (options w S i j).card

theorem weight_sum (w : Common x z) (S : Finset (Fin m)) (j : Fin m) :
    ∑ i, weights w S i j = S.card := by
  have h : (available w S j).card = S.card := by
    apply card_image_of_injective
    exact fun a b e ↦ (edge_spec w a j).2.symm.trans
      ((congrArg w.val.val e).trans (edge_spec w b j).2)
  simpa [weights,options,h] using sum_fiberwise (available w S j) z.val (fun _ ↦ (1:ℝ))

theorem weight_bound (w : Common x z) (S : Finset (Fin m)) (i j : Fin m) :
    weights w S i j ≤ mult x z i j := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro s hs
  obtain ⟨ha,hz⟩ := mem_filter.mp hs
  obtain ⟨c,_,rfl⟩ := mem_image.mp ha
  exact mem_filter.mpr ⟨mem_univ _,(edge_spec w c j).1,hz⟩

def AgreeOff (T : Finset (Common x z)) (S : Finset (Fin m)) : Prop :=
  ∀ u ∈ T, ∀ w ∈ T, ∀ c ∉ S, edge u c = edge w c

theorem edge_mem {T : Finset (Common x z)} {S : Finset (Fin m)} (h : AgreeOff T S)
    {u w : Common x z} (hu : u ∈ T) (hw : w ∈ T) {c : Fin m} (hc : c ∈ S) (j : Fin m) :
    edge u c j ∈ options w S (pairing u c j) j := by
  let d := w.val.val (edge u c j)
  have he : edge w d j = edge u c j := by
    apply (boxOf w.property.1).injective
    rw [edge,Equiv.apply_symm_apply]
    exact Prod.ext (edge_spec u c j).1.symm rfl
  have hd : d ∈ S := by
    by_contra hn
    rw [show edge w d = edge u d from h w hw u hu d hn] at he
    have he' : d = c := (edge_spec u d j).2.symm.trans
      ((congrArg u.val.val he).trans (edge_spec u c j).2)
    exact hn (he'.symm ▸ hc)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨d,hd,he⟩,rfl⟩

theorem edge_count {T : Finset (Common x z)} {S : Finset (Fin m)} (h : AgreeOff T S)
    {w : Common x z} (hw : w ∈ T) {c : Fin m} (hc : c ∈ S) :
    ((T.image (fun u ↦ edge u c)).card : ℝ) ≤ (weights w S).permanent := by
  let F := fun σ : Perm (Fin m) ↦ Fintype.piFinset (fun j ↦ options w S (σ j) j)
  have hi : T.image (fun u ↦ edge u c) ⊆ univ.biUnion F := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨pairing u c,mem_univ _,Fintype.mem_piFinset.mpr
      (edge_mem h hu hw hc)⟩
  apply (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hi).trans card_biUnion_le)).trans
  simp [F,Matrix.permanent,weights]

def price (δ : ℝ) (B : Fin m → ℕ) (d : ℕ) :=
  ∏ j, (exp (δ-1) * (d + (B j : ℝ)))

theorem count {δ : ℝ} (hδ : 0 ≤ δ) {B : Fin m → ℕ} (hb : ∀ j, 0 < B j)
    (hm : ∀ i j, (mult x z i j : ℝ) ≤ δ * B j)
    (S : Finset (Fin m)) (T : Finset (Common x z)) (h : AgreeOff T S) :
    (T.card : ℝ) ≤ ∏ d ∈ range S.card, price δ B (d+1) := by
  have hp (d) : 0 ≤ price δ B d := prod_nonneg fun _ _ ↦ by positivity
  induction S using Finset.induction_on generalizing T with
  | empty =>
    simp only [card_empty,range_zero,prod_empty]
    apply Nat.cast_le_one.mpr
    apply card_le_one.mpr
    intro u hu w hw
    apply Subtype.ext
    apply Subtype.ext
    funext s
    have he := congrFun (h u hu w hw (u.val.val s) (notMem_empty _)) (x.val s)
    have hs : edge u (u.val.val s) (x.val s) = s :=
      (boxOf u.property.1).symm_apply_apply s
    rw [hs] at he
    exact ((congrArg w.val.val he).trans (edge_spec w _ _).2).symm
  | @insert c S hc ih =>
    obtain he | ⟨w,hw⟩ := T.eq_empty_or_nonempty
    · rw [he,card_empty,Nat.cast_zero]
      exact prod_nonneg fun d _ ↦ hp _
    let f := fun u : Common x z ↦ edge u c
    have hu : ((T.image f).card : ℝ) ≤ price δ B (insert c S).card := by
      apply (edge_count h hw (mem_insert_self c S)).trans
      apply shifted (weights w (insert c S)) (fun j ↦ ((insert c S).card : ℝ) + B j)
        (fun _ _ ↦ Nat.cast_nonneg _) _ _ hδ
      · intro j
        rw [weight_sum]
        exact lt_add_of_pos_right _ (Nat.cast_pos.mpr (hb j))
      · intro i j
        rw [weight_sum,add_sub_cancel_left]
        exact (weight_bound _ _ _ _).trans (hm i j)
    have hn := mul_le_mul_of_nonneg_right hu
      (prod_nonneg (s := range S.card) (f := fun d ↦ price δ B (d+1)) (fun d _ ↦ hp _))
    rw [card_insert_of_notMem hc] at hn
    rw [card_insert_of_notMem hc,prod_range_succ,mul_comm]
    apply le_trans _ hn
    rw [← nsmul_eq_mul,← sum_const]
    have he : (T.card : ℝ) = ∑ a ∈ T.image f, ∑ _ ∈ T.filter (fun u ↦ f u = a), (1:ℝ) := by
      rw [sum_fiberwise_of_maps_to (fun u hu ↦ mem_image_of_mem f hu)]
      simp
    rw [he]
    apply sum_le_sum
    intro a _
    simp only [sum_const,nsmul_eq_mul,mul_one]
    apply ih
    intro u hu v hv d hd
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    by_cases e : d = c
    · subst d
      exact hu'.trans hv'.symm
    exact h u hu v hv d (by simp [e,hd])

end
end
end Sudoku.Matching
