module

public import Sudoku.RectangleFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Row Gram bounds for an arbitrary number of recorded words -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Network.Masking
open Network.Letters (rowGram)
open scoped ComplexConjugate Classical BigOperators
noncomputable section
variable {m k : ℕ}

theorem gram_identity (p : Marks m k) (u v : Labels m k) :
    (𝔼 x, response p x u * conj (response p x v)) =
      (↑(∏ i, rowGram (p i) (u i) (v i)) : ℂ) := by
  unfold rowGram
  rw [prod_mean]
  simp only [response,map_prod,map_div₀,map_natCast,Complex.conj_ofReal,
    expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    Complex.ofReal_prod,Complex.ofReal_div,prod_mul_distrib]

theorem response_energy (F : Tests m k) (p : Marks m k) (g : Labels m k → ℂ)
    (he : ∀ x, F p x = ∑ y, g y * response p x y) :
    (massSq F p : ℂ) = ∑ u, ∑ v, g u * conj (g v) *
      (↑(∏ i, rowGram (p i) (u i) (v i)) : ℂ) := by
  have hx (x) : (↑(‖F p x‖^2) : ℂ) = ∑ u, ∑ v,
      g u * conj (g v) * (response p x u * conj (response p x v)) := by
    rw [he,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [map_mul,mul_mul_mul_comm]
  have hcast (a : Labels m k → ℝ) : (↑(𝔼 x, a x) : ℂ) = 𝔼 x, (a x : ℂ) := by
    simp [expect_univ,NNRat.smul_def]
  rw [massSq,hcast]
  simp_rw [hx,expect_sum_comm,← mul_expect,gram_identity]

theorem gram_product (p : Marks m k) :
    (∑ u : Labels m k, ∑ v : Labels m k, ∏ i, |rowGram (p i) (u i) (v i)|) =
      ∏ i, ∑ x, ∑ y, |rowGram (p i) x y| := by
  simp only [Fintype.prod_sum]

def flatCost (m : ℕ) := (8*(m:ℝ)) * (m * exp 4)

theorem gram_row (hm : 0 < m) (S : SymbolAction.Positions m) :
    ∑ x, ∑ y, |rowGram S x y| ≤ flatCost m ^ S.card := by
  let p : Mask m := fun _ ↦ S
  let d : Fin m := ⟨0,hm⟩
  have ht := (flat_gram d p).trans
    (mul_le_mul_of_nonneg_left (flat_row d p) (by positivity))
  have he : markCount p = S.card * m := by simp [markCount,p,mul_comm]
  rw [gram_product,he,← mul_pow,pow_mul] at ht
  apply le_of_pow_le_pow_left₀ hm.ne' (by unfold flatCost; positivity)
  simpa only [p,prod_const,card_univ,Fintype.card_fin,flatCost] using ht

theorem gram_bound (hm : 0 < m) (p : Marks m k) :
    (∑ u : Labels m k, ∑ v : Labels m k, ∏ i, |rowGram (p i) (u i) (v i)|) ≤
      flatCost m ^ total p := by
  rw [gram_product,total,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ gram_row hm _

theorem response_l1 (F : Tests m k) (p : Marks m k)
    (g : Labels m k → ℂ) (he : ∀ x, F p x = ∑ y, g y * response p x y)
    {A : ℝ} (hb : ∀ y, ‖g y‖ ≤ A) :
    massSq F p ≤ A^2 * ∏ i, ∑ x, ∑ y, |rowGram (p i) x y| := by
  apply le_trans (Real.le_norm_self _)
  rw [← Complex.norm_real,response_energy F p g he,← gram_product]
  simp only [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u _
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro v _
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real,norm_prod,Real.norm_eq_abs,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb u) (hb v) (norm_nonneg _)
    ((norm_nonneg _).trans (hb u))) (prod_nonneg fun _ _ ↦ abs_nonneg _)

theorem uniform_response (hm : 0 < m) (F : Tests m k) (p : Marks m k)
    (g : Labels m k → ℂ) (he : ∀ x, F p x = ∑ y, g y * response p x y)
    {A : ℝ} (hb : ∀ y, ‖g y‖ ≤ A) :
    massSq F p ≤ A^2 * flatCost m ^ total p := by
  apply (response_l1 F p g he hb).trans
  rw [← gram_product]
  exact mul_le_mul_of_nonneg_left (gram_bound hm p) (sq_nonneg A)

theorem marks_mass (hm : 0 < m) (hk : k ≤ m) :
    ∑ p : Marks m k, ((m:ℝ)^3)⁻¹ ^ total p ≤ exp 1 := by
  let t := ((m:ℝ)^3)⁻¹
  have hu : (univ : Finset (SymbolAction.Positions m)) =
      (univ : SymbolAction.Positions m).powerset := by ext; simp
  have he : ∑ S : SymbolAction.Positions m, t^S.card = (1+t)^(m^2) := by
    have h := prod_one_add (univ : SymbolAction.Positions m) (f := fun _ ↦ t)
    simpa only [hu,prod_const,card_univ,Fintype.card_fin] using h.symm
  simp only [total,← prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun _ : Fin k ↦ fun S : SymbolAction.Positions m ↦ t^S.card)]
  change ∏ _i : Fin k, (∑ S : SymbolAction.Positions m, t^S.card) ≤ _
  rw [he,prod_const,card_univ,Fintype.card_fin]
  apply le_trans _ (mask_mass hm)
  simp only [markCount,← prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun _ : Fin m ↦ fun S : SymbolAction.Positions m ↦ t^S.card)]
  change _ ≤ ∏ _i : Fin m, (∑ S : SymbolAction.Positions m, t^S.card)
  rw [he,prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ (one_le_pow₀ (by unfold t; simp)) hk

end
end
end Sudoku.Rect.Stack
