module

public import Sudoku.RectangleWord
public import Sudoku.DenseShapes

/-! # The six coefficients as finite sums over distinct ordered sites -/

namespace Sudoku.Rect
@[expose] public section
open Mesh Finset Filter Topology
open scoped Classical
noncomputable section
variable {m k h n b : ℕ}

def weightedJet (h : ℕ) (t : Fin n → Index m k) :=
  siteMoment h t * ratioJet h (List.ofFn t).reverse

theorem weighted_perm (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (hn : n < m)
    (f : Placement m h) (t : Fin n → Index m k) (σ : Equiv.Perm (Fin n)) :
    weightedJet h (t ∘ σ) = weightedJet h t := by
  simp only [weightedJet,siteMoment,multiplicity_perm,← ratio_jet hm hh hk f hn,
    mixedJet_perm (shifted_analytic hm hh hk f)]

def shapeJet (m k h n b : ℕ) :=
  ∑ z ∈ shapes b n, (n.factorial : ℂ) / orderFactor z *
    ∑ p : Fin b → Index m k with Function.Injective p, weightedJet h (p ∘ z)

theorem support_shape (hm : 7 ≤ m) (hh : h < m) (hk : k < m)
    (hn : n ∈ Icc 1 6) (hb : b ∈ Icc 1 3) (f : Placement m h) :
    supportSum b (weightedJet (m := m) (k := k) (n := n) h) = shapeJet m k h n b := by
  have hl : n < m := ((mem_Icc.mp hn).2).trans_lt hm
  unfold supportSum shapeJet
  simp_rw [mul_sum]
  rw [sum_comm (s := shapes b n)]
  apply sum_congr rfl
  intro p _
  exact sum_shapes hb hn (fun z ↦ weightedJet h (p ∘ z))
    (fun z σ ↦ weighted_perm (by omega) hh hk hl f (p ∘ z) σ)

def arithmeticJet (m k h n : ℕ) :=
  shapeJet m k h n 1 + shapeJet m k h n 2 / 2 + shapeJet m k h n 3 / 6

theorem repeated_arithmetic (hm : 7 ≤ m) (hh : h < m) (hk : k < m)
    (f : Placement m h) (hn : n ∈ Icc 1 6) :
    repeatedJet k f n = arithmeticJet m k h n := by
  have hl : n < m := ((mem_Icc.mp hn).2).trans_lt hm
  unfold repeatedJet
  simp_rw [ratio_jet (by omega) hh hk f hl]
  change (∑ t : Fin n → Index m k with repeated t, weightedJet h t) = _
  rw [three_supports hn (weightedJet h),div_one,
    support_shape hm hh hk hn (by decide : 1 ∈ Icc 1 3) f,
    support_shape hm hh hk hn (by decide : 2 ∈ Icc 1 3) f,
    support_shape hm hh hk hn (by decide : 3 ∈ Icc 1 3) f]
  rfl

theorem polynomial_arithmetic (hm : 7 ≤ m) (hh : h < m) (hk : k < m)
    (f : Placement m h) :
    logPolynomial (repeatedJet k f) = logPolynomial (arithmeticJet m k h) := by
  unfold logPolynomial
  rw [repeated_arithmetic hm hh hk f (by decide : 2 ∈ Icc 1 6),
    repeated_arithmetic hm hh hk f (by decide : 3 ∈ Icc 1 6),
    repeated_arithmetic hm hh hk f (by decide : 4 ∈ Icc 1 6),
    repeated_arithmetic hm hh hk f (by decide : 5 ∈ Icc 1 6),
    repeated_arithmetic hm hh hk f (by decide : 6 ∈ Icc 1 6)]

def ArithmeticEstimate : Prop :=
  ∃ r : ℕ → ℝ, Tendsto (fun m : ℕ ↦ (m:ℝ)*r m) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∀ k h : ℕ, h < m → 0 < k → k+1 < m →
      ‖logPolynomial (arithmeticJet m k h) - correction m k h‖ ≤ r m

theorem repeated_of_arithmetic (hc : ArithmeticEstimate) : RepeatedEstimate := by
  obtain ⟨r,hr,he⟩ := hc
  refine ⟨r,hr,?_⟩
  filter_upwards [he,eventually_ge_atTop 7] with m he hm k h hh hk hu
  let f : Placement m h := ⟨forbidden hh.le, forbidden_inj hh.le⟩
  refine ⟨f,?_⟩
  rw [polynomial_arithmetic hm hh (by omega) f]
  exact he k h hh hk hu

theorem statement_of_arithmetic (hc : ArithmeticEstimate) (hd : DependenceEstimate) : Statement :=
  statement_of_repeated (repeated_of_arithmetic hc) hd

end
end
end Sudoku.Rect
