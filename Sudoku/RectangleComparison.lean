module

public import Sudoku.RectangleModes
public import Sudoku.ProductTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact transfer to independent Poisson weights

The degree cutoff is `m²` also for the dummy cells: no column has more than
`m²` entries. For an invariant insertion, only terms with the prescribed
margins survive. The central region can be any invariant set on which the
comparison polynomial does not vanish.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ}

abbrev Table (m k : ℕ) := Index m k → Fin (m^2+1)
def counts (d : Table m k) : Index m k → ℕ := fun e ↦ (d e).val
def coeff (h : ℕ) (d : Table m k) :=
  ∏ e, Mesh.coefficient (target m k h e) (counts d e)
def tables (m k h : ℕ) := univ.filter fun d : Table m k ↦ Margins h (counts d)

def tablePoly (h : ℕ) (z : Array m k) :=
  ∑ d ∈ tables m k h, coeff h d * monomial z (counts d)

def psi (h : ℕ) (z : Array m k) := (comparison m k h : ℂ) * tablePoly h z

def cellWeight (m μ : ℕ) (w : ℂ) :=
  ∑ j : Fin (m^2+1), Mesh.coefficient μ j.val * (w ^ j.val / w ^ μ)

def productAverage (ζ : ℂ) (q h : ℕ) (F : Array m k → ℂ) :=
  mass ζ q fun z ↦ F z * ∏ e, cellWeight m (target m k h e) (z e)

theorem psi_shift (h : ℕ) (l : Line m k) (u : ℂ) (z : Array m k) :
    psi h (shift l u z) = psi h z * u ^ deg (target m k h) l := by
  rw [psi,psi,mul_assoc,tablePoly,tablePoly,sum_mul]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro d hd
  have he : Margins h (counts d) := (mem_filter.mp hd).2
  rw [monomial_shift,congrFun he l,mul_assoc]

theorem product_modes (ζ : ℂ) (q h : ℕ) (F : Array m k → ℂ) :
    productAverage ζ q h F =
      (∑ d : Table m k, coeff h d * mode ζ q h F (counts d)) /
        (q : ℂ)^Fintype.card (Index m k) := by
  unfold productAverage mass
  congr 1
  simp only [cellWeight, Fintype.prod_sum, prod_mul_distrib, prod_div_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [mode, mul_sum]
  apply sum_congr rfl
  intro w _
  unfold monomial coeff counts
  ring

theorem projection (hz : IsPrimitiveRoot ζ q) (hq : m^3 < q)
    (hh : h < m) (hk : k < m) {F : Array m k → ℂ} (hf : Invariant F) :
    productAverage ζ q h F = mass ζ q (fun z ↦ F z *
      (tablePoly h z / monomial z (target m k h))) := by
  rw [product_modes, mass]
  congr 1
  rw [← sum_subset (subset_univ (tables m k h))]
  · simp only [tablePoly, div_eq_mul_inv, sum_mul, mul_sum]
    rw [sum_comm (f := fun w d ↦ F (phase ζ w) * (coeff h d * monomial (phase ζ w)
      (counts d) * (monomial (phase ζ w) (target m k h))⁻¹))]
    apply sum_congr rfl
    intro d _
    rw [mode, mul_sum]
    apply sum_congr rfl
    intro w _
    ring
  · intro d _ hn
    apply mul_eq_zero_of_right
    by_contra hne
    exact hn (mem_filter.mpr ⟨mem_univ _, mode_margins hz hq hh hk hf
      (fun e ↦ Nat.le_of_lt_succ (d e).isLt) hne⟩)

def ratio (f : Placement m h) (z : Array m k) := generating f z / psi h z

theorem ratio_invariant (hh : h < m) (hk : k < m) (f : Placement m h) :
    Invariant (k := k) (ratio f) := by
  intro l u hu z
  rw [ratio,generating_shift hh hk,psi_shift, mul_div_mul_right _ _ (pow_ne_zero _ hu)]
  rfl

def Stable (R : Set (Array m k)) := ∀ l u, u ≠ 0 → ∀ z, shift l u z ∈ R ↔ z ∈ R

theorem stack_comparison (hz : IsPrimitiveRoot ζ q) (hq : m^3 < q)
    (hh : h < m) (hk : k < m) (f : Placement m h)
    (R : Set (Array m k)) (hr : Stable R) (hn : ∀ z ∈ R, psi h z ≠ 0) :
    (prob m k h : ℂ) =
      (comparison m k h : ℂ) * productAverage ζ q h (R.indicator (ratio f)) +
        mass ζ q (Rᶜ.indicator (integrand f)) := by
  have hf : Invariant (R.indicator (ratio f)) := by
    intro l u hu z
    by_cases he : z ∈ R
    · rw [Set.indicator_of_mem ((hr l u hu z).mpr he), Set.indicator_of_mem he,
        ratio_invariant hh hk f l u hu z]
    · rw [Set.indicator_of_notMem (mt (hr l u hu z).mp he), Set.indicator_of_notMem he]
  have hq' := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hh) (by decide : 2 ≤ 3)).trans_lt hq
  rw [← inversion hz hq' hh.le f, projection hz hq hh hk hf, mass,mass,mass,
    ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  apply congrArg (· / _)
  apply sum_congr rfl
  intro w _
  by_cases he : phase ζ w ∈ R
  · rw [Set.indicator_of_mem he,Set.indicator_of_notMem (show phase ζ w ∉ Rᶜ from
      fun h ↦ h he),add_zero,integrand,ratio]
    have hs := hn _ he
    generalize phase ζ w = z at *
    rw [show (comparison m k h : ℂ) * (generating f z / psi h z *
          (tablePoly h z / monomial z (target m k h))) =
        (generating f z / psi h z * psi h z) / monomial z (target m k h) from by
          unfold psi; ring,div_mul_cancel₀ _ hs]
  · rw [Set.indicator_of_notMem he,Set.indicator_of_mem (show phase ζ w ∈ Rᶜ from he),
      zero_mul,mul_zero,zero_add]

end
end
end Sudoku.Rect
