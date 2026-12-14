module

public import Sudoku.CumulantStep
public import Sudoku.FrozenBound
public import Sudoku.Oscillation

/-! # A finite third-order estimate for the raw comparison average -/

namespace Sudoku.Mesh
@[expose] public section
open Finset AnalyticWeights Real
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ} {A t : ℝ} {f : (Cell m → ℂ) → ℂ}

theorem cumulant_bound [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hq : m^2 < q) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hf : regular 1 (radius m) f) (ht : t ≤ 1/100)
    (hi : Increments (meshPoint (q := q) ζ) (nearLaw ζ m) 1 (radius m) t f)
    (ha : 0 ≤ A) (hb : ∀ z, inside 1 (radius m) z →
      ‖comparisonRatio z - Complex.exp (f z)‖ ≤ A * ‖Complex.exp (f z)‖) :
    let B := Complex.exp (AnalyticWeights.envelope (meshPoint (q := q) ζ) (nearLaw ζ m) f univ 1)
    ‖productAverage ζ q ((rawRegion m).indicator comparisonRatio) - B‖ ≤
      ((penalty m + (1+farCost m))^(m^2) * budget m A (400*t^4) - 1) * ‖B‖ := by
  have h := near_law hz hm hq hg hl
  exact comparison_bound hz hm hq hg hl ⟨h.cubic_scheme hf ht hi,ha,by
    simpa only [h.envelope_empty] using hb⟩

theorem oscillation_bound [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000 ≤ m)
    (hq : m^2 < q) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hf : regular 1 (radius m) f) {d : ℝ} (hd : 0 < d) (ht : 64*d ≤ 1/100)
    (ho : Oscillation 1 (radius m) d f)
    (ha : 0 ≤ A) (hb : ∀ z, inside 1 (radius m) z →
      ‖comparisonRatio z - Complex.exp (f z)‖ ≤ A * ‖Complex.exp (f z)‖) :
    let B := Complex.exp (AnalyticWeights.envelope (meshPoint (q := q) ζ) (nearLaw ζ m) f univ 1)
    ‖productAverage ζ q ((rawRegion m).indicator comparisonRatio) - B‖ ≤
      ((penalty m + (1+farCost m))^(m^2) * budget m A (400*(64*d)^4) - 1) * ‖B‖ :=
  cumulant_bound hz hm hq hg hl hf ht ((near_law hz hm hq hg hl).increments hf hd ho) ha hb

end
end
end Sudoku.Mesh
