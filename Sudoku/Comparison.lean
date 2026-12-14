module

public import Sudoku.Margins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A finite Fourier comparison with a random contingency table

On a mesh with more than `m³` points per coordinate, the equal-margin
projection is exact. We can compare on any invariant region where the
block permanent does not vanish, with no assumption on its complement.
-/

namespace Sudoku
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

def GaugeInvariant (F : (Cell m → ℂ) → ℂ) : Prop :=
  ∀ (z : Cell m → ℂ) (a b : Fin m → ℂ), (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
    F (rescale z a b) = F z

theorem permanent_rescale (z : Cell m → ℂ) (a b : Fin m → ℂ) :
    (permMatrix (rescale z a b)).permanent =
      (permMatrix z).permanent * (∏ i, a i) * ∏ j, b j := by
  simp only [Matrix.permanent, permMatrix, Matrix.of_apply, rescale, prod_mul_distrib,
    sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [Equiv.prod_comp σ b]

theorem block_rescale (z : Cell m → ℂ) (a b : Fin m → ℂ) :
    blockAverage (rescale z a b) =
      blockAverage z * (∏ i, a i) ^ (m ^ 2) * (∏ j, b j) ^ (m ^ 2) := by
  have h (f : Fin m → ℂ) : ∏ s : Slots m, f s.1 = (∏ i, f i) ^ (m ^ 2) := by
    rw [Fintype.prod_prod_type]
    simp [Symbol, prod_pow]
  simp only [blockAverage, Matrix.permanent, blockMatrix, Matrix.of_apply, rescale,
    prod_mul_distrib, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [Equiv.prod_comp σ (fun s ↦ b s.1), h, h]
  ring

def comparisonRatio (z : Cell m → ℂ) :=
  ((permMatrix z).permanent / m.factorial) ^ (m ^ 2) / blockAverage z

theorem ratio_invariant (m : ℕ) : GaugeInvariant (comparisonRatio (m := m)) := by
  intro z a b ha hb
  have ha' := pow_ne_zero (m ^ 2) (prod_ne_zero_iff.mpr (fun i _ ↦ ha i) :
    (∏ i, a i) ≠ 0)
  have hb' := pow_ne_zero (m ^ 2) (prod_ne_zero_iff.mpr (fun i _ ↦ hb i) :
    (∏ i, b i) ≠ 0)
  rw [comparisonRatio, permanent_rescale, block_rescale, mul_div_right_comm,
    mul_div_right_comm, mul_pow, mul_pow, mul_div_mul_right _ _ hb',
    mul_div_mul_right _ _ ha']
  rfl

theorem root_add (hz : IsPrimitiveRoot ζ q) [NeZero q] (u v : Fin q) :
    ζ ^ (u + v).val = ζ ^ u.val * ζ ^ v.val := by
  rw [Fin.val_add, ← pow_add]
  exact (congrArg (fun r ↦ ζ ^ ((u.val + v.val) % r)) hz.eq_orderOf).trans
    (pow_mod_orderOf ζ _)

theorem phase_shift (hz : IsPrimitiveRoot ζ q) [NeZero q] (a b : Shifts m q)
    (k : Cell m → Fin q) :
    phase ζ (Equiv.addRight (fun e : Cell m ↦ a e.1 + b e.2) k) =
      rescale (phase ζ k) (linePhase ζ a) (linePhase ζ b) := by
  funext e
  change ζ ^ (k e + (a e.1 + b e.2)).val = _
  rw [root_add hz, root_add hz, ← mul_assoc]
  rfl

private theorem translate_sum (hz : IsPrimitiveRoot ζ q) [NeZero q]
    {F : (Cell m → ℂ) → ℂ} (hf : GaugeInvariant F) (a b : Shifts m q) :
    ∑ k : Cell m → Fin q, F (phase ζ k) *
        multinomialWeight (rescale (phase ζ k) (linePhase ζ a) (linePhase ζ b)) =
      ∑ k : Cell m → Fin q, F (phase ζ k) * multinomialWeight (phase ζ k) := by
  let d : Cell m → Fin q := fun e ↦ a e.1 + b e.2
  rw [← Equiv.sum_comp (Equiv.addRight d)
    (fun k ↦ F (phase ζ k) * multinomialWeight (phase ζ k))]
  apply sum_congr rfl
  intro k _
  rw [phase_shift hz a b, hf _ (linePhase ζ a) (linePhase ζ b)
    (fun _ ↦ pow_ne_zero _ (hz.ne_zero (NeZero.ne q)))
    (fun _ ↦ pow_ne_zero _ (hz.ne_zero (NeZero.ne q)))]

theorem compare_margins (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q)
    {F : (Cell m → ℂ) → ℂ} (hf : GaugeInvariant F) :
    ∑ k : Cell m → Fin q, F (phase ζ k) * multinomialWeight (phase ζ k) =
      ∑ k : Cell m → Fin q, F (phase ζ k) * (marginSum (phase ζ k) / ∏ e, phase ζ k e ^ m) := by
  have hq0 : q ≠ 0 := (Nat.zero_le _ |>.trans_lt hq).ne'
  let _ : NeZero q := ⟨hq0⟩
  have hc : ((q : ℂ) ^ m) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq0))
  apply mul_left_cancel₀ hc
  trans ∑ a : Shifts m q, ∑ b : Shifts m q, ∑ k : Cell m → Fin q, F (phase ζ k) *
    multinomialWeight (rescale (phase ζ k) (linePhase ζ a) (linePhase ζ b))
  · simp only [translate_sum hz hf, sum_const, card_univ, Shifts, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sq, mul_assoc]
  simp_rw [sum_comm (γ := Shifts m q) (α := Cell m → Fin q)]
  simp only [← mul_sum, margin_projection hz hq]
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem table_comparison (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q)
    {F : (Cell m → ℂ) → ℂ} (hf : GaugeInvariant F) :
    (skeletonMain m : ℂ) * (∑ k : Cell m → Fin q, F (phase ζ k) * multinomialWeight (phase ζ k)) =
      ((m ^ 3).factorial : ℂ) * ∑ k : Cell m → Fin q,
        F (phase ζ k) * (blockAverage (phase ζ k) / ∏ e, phase ζ k e ^ m) := by
  have hp (z : Cell m → ℂ) : (skeletonMain m : ℂ) * marginSum z =
      ((m ^ 3).factorial : ℂ) * blockAverage z := by
    rw [skeletonMain, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_natCast, div_mul_eq_mul_div, margin_permanent, blockAverage,
      mul_div_assoc]
  rw [compare_margins hz hq hf, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_left_comm, ← mul_div_assoc, hp, mul_div_assoc, mul_left_comm]

theorem region_comparison (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q)
    (R : Set (Cell m → ℂ))
    (hr : ∀ z a b, (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → (rescale z a b ∈ R ↔ z ∈ R))
    (hn : ∀ z ∈ R, blockAverage z ≠ 0) :
    (∑ k : Cell m → Fin q, R.indicator integrand (phase ζ k)) =
      (skeletonMain m : ℂ) / (m ^ 3).factorial *
        ∑ k : Cell m → Fin q,
          R.indicator comparisonRatio (phase ζ k) * multinomialWeight (phase ζ k) := by
  have hf : GaugeInvariant (R.indicator comparisonRatio) := by
    intro z a b ha hb
    simp only [Set.indicator, hr z a b ha hb, ratio_invariant m z a b ha hb]
  have hfac : ((m ^ 3).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_eq_mul_div, table_comparison hz hq hf, mul_div_cancel_left₀ _ hfac]
  apply sum_congr rfl
  intro k _
  by_cases h : phase ζ k ∈ R
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, comparisonRatio,
      ← mul_div_assoc, div_mul_cancel₀ _ (hn _ h)]
    rfl
  · simp [h]

end
end
end Sudoku
