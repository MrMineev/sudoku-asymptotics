module

public import Sudoku.CloseTail
public import Sudoku.Exceptions
import Mathlib.Tactic.Ring

/-! # Removing the gauge-close error from the table comparison -/

namespace Sudoku.Mesh
@[expose] public section
open Real Finset
open scoped Classical
noncomputable section
variable {m q K : ℕ} {ζ : ℂ} {ρ δ : ℝ} {z : Cell m → ℂ}

def sparse (m : ℕ) (ρ : ℝ) (K : ℕ) : Set (Cell m → ℂ) :=
  saturation fun w ↦ (∀ e, ‖w e‖ = 1) ∧ w ∉ outliers ρ K

theorem sparse_nonzero (hm : 0 < m) (hr : 0 ≤ ρ) (hs : ρ + 3 * K / (m : ℝ) ≤ 1 / 4096)
    (h : z ∈ sparse m ρ K) :
    (permMatrix z).permanent ≠ 0 ∧ blockAverage z ≠ 0 := by
  obtain ⟨a,b,_,_,hu,ho⟩ := h
  let F := univ.filter fun e ↦ ρ ≤ ‖rescale z a b e - 1‖
  have hf : F.card < K := lt_of_not_ge ho
  have he : ρ + 3 * F.card / (m : ℝ) ≤ 1 / 4096 := by
    apply le_trans _ hs
    gcongr
  have hn := exceptions_nonzero (z := rescale z a b) hm hr F
    (fun e h ↦ le_of_not_ge fun ht ↦ h (mem_filter.mpr ⟨mem_univ _, ht⟩))
    (fun e _ ↦ by rw [hu]; norm_num) he
  exact nonzero_of_rescale hn.1 hn.2

theorem sparse_comparison (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q)
    (hr : 0 ≤ ρ) (hs : ρ + 3 * K / (m : ℝ) ≤ 1 / 4096) :
    (skeletonCount m : ℂ) =
      (skeletonMain m : ℂ) * tableAverage ζ q ((sparse m ρ K).indicator comparisonRatio) +
        regionTail ζ q (sparse m ρ K) :=
  skeleton_comparison hz hq _ (saturation_invariant _) (fun _ h ↦ (sparse_nonzero hm hr hs h).2)

theorem sparse_outliers [NeZero q] (hz : IsPrimitiveRoot ζ q) (k : Cell m → Fin q)
    (h : phase ζ k ∉ sparse m ρ K) (a b : Shifts m q) :
    rotate ζ (phase ζ k) a b ∈ outliers ρ K := by
  have hn (x : Shifts m q) (i) : linePhase ζ x i ≠ 0 :=
    pow_ne_zero _ (hz.ne_zero (NeZero.ne q))
  by_contra ho
  exact h ⟨_, _, hn a, hn b, unit hz (fun e ↦ by simp [phase, hz.norm'_eq_one (NeZero.ne q)]) a b, ho⟩

def remaining (ζ : ℂ) (q : ℕ) (R : Set (Cell m → ℂ)) (δ : ℝ) :=
  regionTail ζ q (R ∪ {w | Close w δ})

theorem tail_split (ζ : ℂ) (q : ℕ) (R : Set (Cell m → ℂ)) (δ : ℝ) :
    regionTail ζ q R = remaining ζ q R δ + regionTail ζ q (R ∪ {w | ¬Close w δ}) := by
  have he (w : Cell m → ℂ) : Rᶜ.indicator integrand w =
      (R ∪ {z | Close z δ})ᶜ.indicator integrand w +
      (R ∪ {z | ¬Close z δ})ᶜ.indicator integrand w := by
    by_cases h : w ∈ R <;> by_cases hc : Close w δ <;> simp [h, hc]
  unfold remaining regionTail
  simp_rw [he, sum_add_distrib, mul_add, add_div]

theorem sparse_error [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hq : 16 * m ^ 2 ≤ q) (hq' : m ^ 3 < q) (hr : 0 ≤ ρ)
    (hs : ρ + 3 * K / (m : ℝ) ≤ 1 / 4096)
    (hd : 6 * (δ + 16 / q) ≤ (1 / 10000000000 : ℝ) ^ 2)
    (ht : log m + 1 ≤ tilt m ρ) :
    ‖(skeletonCount m : ℂ) -
      (skeletonMain m : ℂ) * tableAverage ζ q ((sparse m ρ K).indicator comparisonRatio) -
      remaining ζ q (sparse m ρ K) δ‖ ≤
      skeletonMain m * exp ((401000000000 + 2 * log q) * m - K * tilt m ρ) := by
  rw [sparse_comparison (by omega) hz hq' hr hs, tail_split ζ q _ δ, add_sub_cancel_left,
    add_sub_cancel_left]
  exact close_tail hz hm hq hr hd ht _ (sparse_outliers hz)

end
end
end Sudoku.Mesh
