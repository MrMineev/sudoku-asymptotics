module

public import Sudoku.LetterReplicas

/-! # Row Gram expansion before taking absolute values -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset SymbolAction
open scoped ComplexConjugate Classical BigOperators
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

def rowGram (S : Positions m) (u v : X m) : ℝ :=
  𝔼 x, (component S u x / (copies S u).card) * (component S v x / (copies S v).card)

theorem response_gram (p : Mask m) (u v : Labels m) :
    (𝔼 x, response p x u * conj (response p x v)) =
      (↑(∏ i, rowGram (p i) (u i) (v i)) : ℂ) := by
  unfold rowGram
  rw [prod_mean]
  simp only [response,map_prod,map_div₀,map_natCast,Complex.conj_ofReal,
    expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    Complex.ofReal_prod,Complex.ofReal_div,prod_mul_distrib]

theorem energy_eq (hz : ∀ e, ‖z e‖ = 1) (c : Centres m) (p : Mask m) :
    (outputEnergy (atFrequency z c) p : ℂ) =
      ∑ u, ∑ v, symbolProduct z c p u * conj (symbolProduct z c p v) *
        (↑(∏ i, rowGram (p i) (u i) (v i)) : ℂ) := by
  have he (x : Labels m) : (↑(‖atFrequency z c p x‖^2) : ℂ) =
      ∑ u, ∑ v, symbolProduct z c p u * conj (symbolProduct z c p v) *
        (response p x u * conj (response p x v)) := by
    rw [frequency_factor,norm_div,show ‖∏ e, z e ^ m‖ = 1 by simp [norm_prod,norm_pow,hz],
      div_one,Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [map_mul,mul_mul_mul_comm]
  have hcast (f : Labels m → ℝ) : (↑(𝔼 x, f x) : ℂ) = 𝔼 x, (f x : ℂ) := by
    simp [expect_univ,NNRat.smul_def]
  rw [outputEnergy,hcast]
  simp_rw [he,expect_sum_comm,← mul_expect,response_gram]

theorem energy_le (hz : ∀ e, ‖z e‖ = 1) (c : Centres m) (p : Mask m) :
    outputEnergy (atFrequency z c) p ≤
      ∑ u, ∑ v, ‖symbolProduct z c p u‖ * ‖symbolProduct z c p v‖ *
        ∏ i, |rowGram (p i) (u i) (v i)| := by
  apply le_trans (Real.le_norm_self _)
  rw [← Complex.norm_real,energy_eq hz c p]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u _
  apply (norm_sum_le _ _).trans
  simp [norm_prod]

end
end
end Sudoku.Network.Letters
