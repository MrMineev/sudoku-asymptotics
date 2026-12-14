module

public import Sudoku.RowModes
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact independent cell weights for gauge-invariant averages

The exponential series stops at `m²` in each cell. On a mesh of order
greater than `m³`, this leaves all contributing Fourier modes unchanged.
-/

namespace Sudoku.Mesh
@[expose] public section
open Finset
noncomputable section
variable {m q : ℕ} {ζ : ℂ} {F : (Cell m → ℂ) → ℂ}

def coefficient (m j : ℕ) : ℂ :=
  ((m.factorial : ℂ) / (m : ℂ)^m) * (m : ℂ)^j / j.factorial

def poissonWeight (m : ℕ) (w : ℂ) : ℂ :=
  ∑ j : Fin (m^2 + 1), coefficient m j.val * (w ^ j.val / w ^ m)

def productAverage (ζ : ℂ) (q : ℕ) (F : (Cell m → ℂ) → ℂ) : ℂ :=
  (∑ k : Cell m → Fin q, F (phase ζ k) * ∏ e, poissonWeight m (phase ζ k e)) / (q : ℂ)^(m^2)

private theorem coefficient_product (hm : 0 < m) {d : Cell m → ℕ}
    (hd : ∑ e, d e = m^3) :
    (∏ e, coefficient m (d e)) =
      (m.factorial : ℂ)^(m^2) / (m^3).factorial * Nat.multinomial univ d := by
  have h := Nat.multinomial_spec univ d
  rw [hd] at h
  have hc := congrArg (Nat.cast : ℕ → ℂ) h
  rw [Nat.cast_mul, Nat.cast_prod] at hc
  have hp : (∏ e, ((d e).factorial : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hf : ((m^3).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show (Nat.multinomial univ d : ℂ) = ((m^3).factorial : ℂ) /
    ∏ e, ((d e).factorial : ℂ) from (eq_div_iff hp).mpr ((mul_comm _ _).trans hc)]
  simp only [coefficient, prod_div_distrib, prod_mul_distrib, prod_const, card_univ,
    show Fintype.card (Cell m) = m^2 by simp [Cell,sq], prod_pow_eq_pow_sum, hd,
    ← pow_mul, show m * m^2 = m^3 by ring]
  field_simp

private theorem table_modes (hm : 0 < m) (ζ : ℂ) (q : ℕ) (F : (Cell m → ℂ) → ℂ) :
    tableAverage ζ q F =
      (∑ d ∈ piAntidiag univ (m^3), (∏ e, coefficient m (d e)) * mode ζ q F d) /
        (q : ℂ)^(m^2) := by
  unfold tableAverage
  congr 1
  simp only [multinomialWeight, sum_pow_eq_sum_piAntidiag, div_eq_mul_inv, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [coefficient_product hm (mem_piAntidiag.mp hd).1, mode, mul_sum]
  apply sum_congr rfl
  intro k _
  unfold monomial
  ring

private theorem product_modes (ζ : ℂ) (q : ℕ) (F : (Cell m → ℂ) → ℂ) :
    productAverage ζ q F =
      (∑ d : Cell m → Fin (m^2+1), (∏ e, coefficient m (d e).val) *
        mode ζ q F (fun e ↦ (d e).val)) / (q : ℂ)^(m^2) := by
  unfold productAverage
  congr 1
  simp only [poissonWeight, Fintype.prod_sum, prod_mul_distrib, prod_div_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [mode, mul_sum]
  apply sum_congr rfl
  intro k _
  unfold monomial
  ring

theorem product_table (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : m^3 < q)
    (hf : GaugeInvariant F) : productAverage ζ q F = tableAverage ζ q F := by
  rw [product_modes, table_modes hm]
  congr 1
  refine sum_bij_ne_zero (fun d _ _ e ↦ (d e).val) ?_ ?_ ?_ (fun _ _ _ ↦ rfl)
  · intro d _ h
    exact mem_piAntidiag.mpr ⟨mode_total hm hz hq hf (right_ne_zero_of_mul h)
      (fun e ↦ Nat.le_of_lt_succ (d e).isLt), fun _ _ ↦ mem_univ _⟩
  · intro d _ _ c _ _ h
    exact funext fun e ↦ Fin.ext (congrFun h e)
  · intro d hd h
    have hc := mode_cell hm hz hq hf (right_ne_zero_of_mul h) (mem_piAntidiag.mp hd).1
    exact ⟨fun e ↦ ⟨d e, Nat.lt_succ_of_le (hc e)⟩, mem_univ _, h, rfl⟩

end
end
end Sudoku.Mesh
