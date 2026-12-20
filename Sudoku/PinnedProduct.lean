module

public import Sudoku.PinnedEnergy

/-! # Pinned symbol permanents and the two-copy estimate -/

namespace Sudoku.Pinning
@[expose] public section
open Network Letters Masking Finset
open Compression (volume)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {H : Finset (Fin m)}

def force (H : Finset (Fin m)) (u : Fin m → Fin m) (A : Square ℂ m) : Square ℂ m :=
  .of fun i j ↦ (if j ∈ H then if i = u j then 1 else 0 else 1) * A i j

def factor (H : Finset (Fin m)) (y : Labels m) (z : Cell m → ℂ)
    (c : Centres m) (p : Mask m) (x : Labels m) (s : Symbol m) :=
  (force H (requests y s) (markedMatrix z c (Network.active p s) (requests x s))).permanent

def coefficient (H : Finset (Fin m)) (y : Labels m) (z : Cell m → ℂ)
    (c : Centres m) (p : Mask m) (x : Labels m) :=
  (volume m : ℂ)^H.card * ∏ s, factor H y z c p x s

theorem indicators (H : Finset (Fin m)) (y : Labels m) (r : Sample m) :
    (weight H y r : ℂ) = (volume m : ℂ)^H.card *
      ∏ s, ∏ i, (if i ∈ H then if r s i = requests y s i then (1 : ℂ) else 0 else 1) := by
  simp only [weight,Complex.ofReal_prod,prod_ite_mem,univ_inter]
  rw [prod_comm (s := (univ : Finset (Symbol m))),← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : (y i).val = fun s ↦ r s i
  · simp [h,requests]
  have hn : ∃ s, r s i ≠ requests y s i :=
    not_forall.mp fun he ↦ h (funext fun s ↦ (he s).symm)
  obtain ⟨s,hs⟩ := hn
  rw [ite_eq_right h,Complex.ofReal_zero,prod_eq_zero (mem_univ s) (ite_eq_right hs),mul_zero]

theorem sum_forced (H : Finset (Fin m)) (y : Labels m) (z : Cell m → ℂ)
    (c : Centres m) (p : Mask m) (x : Labels m) :
    ∑ r, (frequencyWeight z r * (weight H y r : ℂ)) * tests c r p x =
      coefficient H y z c p x / ∏ e, z e ^ m := by
  simp only [mul_right_comm (frequencyWeight z _) _ (tests c _ p x)]
  simp only [frequencyWeight,prod_div_distrib,div_mul_eq_mul_div,marked_monomial,indicators,
    ← sum_div,coefficient,factor,Matrix.permanent,Fintype.prod_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro r _
  simp only [force,Matrix.of_apply,prod_mul_distrib]
  ring

theorem spectrum_eq (H : Finset (Fin m)) (y : Labels m) (z : Cell m → ℂ)
    (c : Centres m) (p : Mask m) (x : Labels m) :
    spectrum (weight H y) z c p x =
      (∑ u, coefficient H y z c p u * Network.response p x u) / ∏ e, z e ^ m := by
  simp only [spectrum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,observation_eq,
    Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,sum_forced,div_mul_eq_mul_div,← sum_div]

theorem pinned_gram (hz : ∀ e, ‖z e‖ = 1) (H : Finset (Fin m)) (y : Labels m)
    (c : Centres m) (p : Mask m) :
    outputEnergy (spectrum (weight H y) z c) p ≤
      ∑ u, ∑ v, ‖coefficient H y z c p u‖ * ‖coefficient H y z c p v‖ *
        ∏ i, |rowGram (p i) (u i) (v i)| := by
  let a := coefficient H y z c p
  have he (x : Labels m) : (↑(‖spectrum (weight H y) z c p x‖^2) : ℂ) =
      ∑ u, ∑ v, a u * conj (a v) *
        (Network.response p x u * conj (Network.response p x v)) := by
    rw [spectrum_eq,norm_div,show ‖∏ e, z e ^ m‖ = 1 by simp [norm_prod,norm_pow,hz],
      div_one,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [map_mul,mul_mul_mul_comm]
  have hcast (f : Labels m → ℝ) : (↑(𝔼 x, f x) : ℂ) = 𝔼 x, (f x : ℂ) := by
    simp [expect_univ,NNRat.smul_def]
  apply le_trans (Real.le_norm_self _)
  rw [← Complex.norm_real,outputEnergy,hcast]
  simp_rw [he,expect_sum_comm,← mul_expect,response_gram]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u _
  apply (norm_sum_le _ _).trans
  simp [a,norm_prod]

theorem pinned_energy (hz : ∀ e, ‖z e‖ = 1) (d : Fin m)
    {y : Labels m} {c : Centres m} {p : Mask m}
    {f : Symbol m → Fin m → ℝ} {B T : Symbol m → ℝ}
    (hf : ∀ s j, 0 ≤ f s j)
    (hb : ∀ s, ((Network.active p s).card : ℝ) + ∑ j, f s j ^ 2 ≤ B s)
    (ht : ∀ x s, ‖factor H y z c p x s‖ ≤
      T s * soloProduct (f s) (Network.active p s) (requests x s)) :
    outputEnergy (spectrum (weight H y) z c) p ≤
      (volume m ^ H.card * ∏ s, T s)^2 *
        ((∏ s, (4 * B s)^(Network.active p s).card) * Letters.rowCost d p) := by
  have hg := two_copies hf (fun i ↦ grouped_nn d (p i)) (grouped_pinned d p) hb
  rw [← grouped_sum d p (fun u v ↦ factors p f u * factors p f v)] at hg
  have hu (x : Labels m) : ‖coefficient H y z c p x‖ ≤
      (volume m ^ H.card * ∏ s, T s) * factors p f (Letters.restrict d p x) := by
    rw [coefficient,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ volume m),norm_prod,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ ht x s).trans
    rw [prod_mul_distrib]
    apply le_of_eq
    congr 1
    apply prod_congr rfl
    intro s _
    apply solo_local
    intro i hi
    simp [Letters.restrict,trim,requests,(mem_filter.mp hi).2]
  apply (pinned_gram hz H y c p).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
  simp only [mul_sum]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (hu u) (hu v) (norm_nonneg _)
    ((norm_nonneg _).trans (hu u))) (prod_nonneg fun _ _ ↦ abs_nonneg _)).trans
  exact le_of_eq (by ring)

end
end
end Sudoku.Pinning
