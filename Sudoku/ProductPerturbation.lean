module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Perturbing independent complex weights by freezing coordinates

At a perturbed site use a second independent draw and ignore the original
one. This keeps every inner average over the same product of local laws.
-/

namespace Sudoku.AnalyticWeights
@[expose] public section
open Finset
noncomputable section
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]

def productMean (p : J → I → ℂ) (F : (J → I) → ℂ) :=
  ∑ t, (∏ j, p j (t j)) * F t

def patch (S : Finset J) (v z : J → I) (j : J) := if j ∈ S then v j else z j

private def exchangePatch (S : Finset J) : Equiv.Perm ((J → I) × (J → I)) where
  toFun t := (patch S t.1 t.2, patch S t.2 t.1)
  invFun t := (patch S t.1 t.2, patch S t.2 t.1)
  left_inv t := by ext j <;> simp [patch] <;> split <;> simp_all
  right_inv t := by ext j <;> simp [patch] <;> split <;> simp_all

theorem productMean_patch {p : J → I → ℂ} (hp : ∀ j, ∑ i, p j i = 1)
    {w : J → I → ℂ} (hw : ∀ j, ∑ i, w j i = 1)
    (d : J → I → ℂ) (S : Finset J) (F : (J → I) → ℂ) :
    productMean (patch S d p) F =
      productMean (patch S d w) (fun v ↦ productMean p (fun z ↦ F (patch S v z))) := by
  let b := patch S p w
  let g := fun t : (J → I) × (J → I) ↦
    (∏ j, patch S d p j (t.1 j)) * F t.1 * ∏ j, b j (t.2 j)
  have he := Equiv.sum_comp (exchangePatch S) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  symm
  refine Eq.trans ?_ (he.trans ?_)
  · unfold productMean
    simp only [mul_sum]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro z _
    have hprod : (∏ j, patch S d w j (v j)) * ∏ j, p j (z j) =
        (∏ j, patch S d p j (patch S v z j)) * ∏ j, b j (patch S z v j) := by
      rw [← prod_mul_distrib,← prod_mul_distrib]
      apply prod_congr rfl
      intro j _
      by_cases hj : j ∈ S <;> simp [b,patch,hj,mul_comm]
    rw [← mul_assoc,hprod,mul_right_comm]
    rfl
  have ht : (∑ t : J → I, ∏ j, b j (t j)) = 1 := by
    rw [← Fintype.prod_sum]
    apply prod_eq_one
    intro j _
    by_cases hj : j ∈ S <;> simp [b,patch,hj,hp,hw]
  simp only [g,← mul_sum,ht,mul_one,productMean]

theorem productMean_expand (p d : J → I → ℂ) (F : (J → I) → ℂ) :
    productMean (p+d) F = ∑ S ∈ univ.powerset, productMean (patch S d p) F := by
  unfold productMean
  rw [sum_comm (s := univ.powerset)]
  apply sum_congr rfl
  intro t _
  rw [← sum_mul]
  congr 1
  simp only [Pi.add_apply]
  simp_rw [add_comm (p _ _)]
  rw [prod_add]
  apply sum_congr rfl
  intro S _
  rw [← prod_mul_prod_compl S (fun j ↦ patch S d p j (t j))]
  congr 1
  · exact prod_congr rfl fun j hj ↦ by simp [patch,hj]
  simp only [compl_eq_univ_sdiff]
  exact prod_congr rfl fun j hj ↦ by simp [patch,(mem_sdiff.mp hj).2]

theorem productMean_term (i₀ : I) {p : J → I → ℂ} (hp : ∀ j, ∑ i, p j i = 1)
    {d : J → I → ℂ} {B : J → I → ℝ} {ε A : ℝ} (ha : 0 ≤ A) (hb : ∀ j i, 0 ≤ B j i)
    (hd : ∀ j, (∑ i, ‖d j i‖ * B j i) ≤ ε)
    (S : Finset J) (F : (J → I) → ℂ)
    (hf : ∀ v, ‖productMean p (fun z ↦ F (patch S v z))‖ ≤ A * ∏ j ∈ S, B j (v j)) :
    ‖productMean (patch S d p) F‖ ≤ A * ε^S.card := by
  classical
  let w := fun (_ : J) (i : I) ↦ if i = i₀ then (1:ℂ) else 0
  let b := fun j i ↦ if j ∈ S then ‖d j i‖ * B j i else ‖w j i‖
  have hw (j) : ∑ i, w j i = 1 := by simp [w]
  have ht (v : J → I) : (∏ j, ‖patch S d w j (v j)‖) * (∏ j ∈ S, B j (v j)) =
      ∏ j, b j (v j) := by
    rw [← prod_mul_prod_compl S (fun j ↦ ‖patch S d w j (v j)‖),
      ← prod_mul_prod_compl S (fun j ↦ b j (v j)),mul_right_comm,← prod_mul_distrib]
    congr 1
    · exact prod_congr rfl fun j hj ↦ by simp [patch,b,hj]
    exact prod_congr rfl fun j hj ↦ by simp [patch,b,mem_compl.mp hj]
  rw [productMean_patch hp hw,productMean]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_prod]
  apply (sum_le_sum (s := univ) fun v _ ↦ mul_le_mul_of_nonneg_left (hf v)
    (prod_nonneg fun _ _ ↦ norm_nonneg _)).trans
  simp_rw [mul_left_comm _ A,ht]
  rw [← mul_sum,← Fintype.prod_sum b]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [← prod_mul_prod_compl S,show (∏ j ∈ Sᶜ, ∑ i, b j i) = 1 by
    apply prod_eq_one
    intro j hj
    simp [b,mem_compl.mp hj,w,apply_ite norm],mul_one,← prod_const]
  apply prod_le_prod₀
  · intro j hj
    simp only [b,ite_eq_left hj]
    exact sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hb j i)
  intro j hj
  simpa only [b,ite_eq_left hj] using hd j

theorem productMean_error (i₀ : I) {p : J → I → ℂ} (hp : ∀ j, ∑ i, p j i = 1)
    {d : J → I → ℂ} {B : J → I → ℝ} {ε A : ℝ} (ha : 0 ≤ A) (hb : ∀ j i, 0 ≤ B j i)
    (hd : ∀ j, (∑ i, ‖d j i‖ * B j i) ≤ ε)
    (F : (J → I) → ℂ)
    (hf : ∀ S v, ‖productMean p (fun z ↦ F (patch S v z))‖ ≤ A * ∏ j ∈ S, B j (v j)) :
    ‖productMean (p+d) F - productMean p F‖ ≤ A * ((1+ε)^Fintype.card J - 1) := by
  have he : ∅ ∈ (univ : Finset J).powerset := by simp
  rw [productMean_expand,← add_sum_erase _ _ he,show patch ∅ d p = p by ext; simp [patch],
    add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun S _ ↦ productMean_term i₀ hp ha hb hd S F (hf S)).trans_eq
  have ht := prod_one_add (univ : Finset J) (f := fun _ ↦ ε)
  rw [← add_sum_erase _ _ he] at ht
  simp only [prod_const,card_univ,card_empty,pow_zero] at ht
  rw [← mul_sum,ht,add_sub_cancel_left]

end
end
end Sudoku.AnalyticWeights
