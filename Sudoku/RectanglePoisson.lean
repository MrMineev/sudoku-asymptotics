module

public import Sudoku.RectangleRegion
public import Sudoku.PoissonDecay
import Mathlib.Tactic.Ring

/-! # Local Poisson cutoffs

The global degree cutoff `m²` is sufficient for the exact table sum but can
be close to the dummy mean. Use the square of each mean instead. On a mesh
larger than `m⁵`, column projection removes all the new terms.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ} {F : Array m k → ℂ}

theorem mean_bounds (hh : h < m) (hk : k+1 < m) (e : Index m k) :
    m ≤ target m k h e ∧ target m k h e ≤ m^2 := by
  rcases e with ⟨_|i,c⟩
  · simp only [target]
    have hl := Nat.mul_le_mul_left m (show 2 ≤ m-k by omega)
    exact ⟨by omega,(Nat.sub_le _ _).trans ((Nat.mul_le_mul_left _ (Nat.sub_le m k)).trans
      (sq m).symm.le)⟩
  · exact ⟨le_rfl,Nat.le_self_pow (by decide : 2 ≠ 0) m⟩

abbrev Wide (m k h : ℕ) := (e : Index m k) → Fin ((target m k h e)^2+1)

def degree (d : Wide m k h) (e : Index m k) := (d e).val

def poisson (ζ : ℂ) (q h : ℕ) (F : Array m k → ℂ) :=
  mass ζ q fun z ↦ F z * ∏ e, Mesh.poissonWeight (target m k h e) (z e)

theorem poisson_modes (ζ : ℂ) (q h : ℕ) (F : Array m k → ℂ) :
    poisson ζ q h F =
      (∑ d : Wide m k h, (∏ e, Mesh.coefficient (target m k h e) (degree d e)) *
        mode ζ q h F (degree d)) / (q : ℂ)^Fintype.card (Index m k) := by
  unfold poisson mass
  congr 1
  simp only [Mesh.poissonWeight,Fintype.prod_sum,prod_mul_distrib,prod_div_distrib,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [mode,mul_sum]
  apply sum_congr rfl
  intro w _
  unfold monomial degree
  ring

theorem wide_bound (hz : IsPrimitiveRoot ζ q) (hq : m^5 < q)
    (hh : h < m) (hk : k+1 < m) (hf : Invariant F)
    {d : Wide m k h} (hne : mode ζ q h F (degree d) ≠ 0) (e : Index m k) :
    degree d e ≤ m^2 := by
  have hm := Nat.zero_lt_of_lt hh
  have hd (a) : degree d a ≤ m^4 :=
    (Nat.le_of_lt_succ (d a).isLt).trans ((Nat.pow_le_pow_left (mean_bounds hh hk a).2 2).trans_eq
      (by ring))
  have hl : deg (degree d) (.inr e.2) < q := by
    refine lt_of_le_of_lt ((sum_le_sum (s := univ) fun i _ ↦ hd (i,e.2)).trans ?_) hq
    simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,smul_eq_mul]
    rw [pow_succ' m 4]
    exact Nat.mul_le_mul_right _ hk.le
  have ht : deg (target m k h) (.inr e.2) < q := by
    rw [target_col hh (by omega)]
    exact ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right hm (by decide : 2 ≤ 5))).trans_lt hq
  have he := mode_line hz ((Nat.one_le_pow _ _ hm).trans_lt hq) hf hne (.inr e.2) hl ht
  rw [target_col hh (by omega)] at he
  exact (single_le_sum (f := fun i ↦ degree d (i,e.2)) (fun _ _ ↦ Nat.zero_le _)
    (mem_univ e.1)).trans (he.le.trans (Nat.sub_le _ _))

def extend (hh : h < m) (hk : k+1 < m) (t : Table m k) : Wide m k h :=
  fun e ↦ ⟨counts t e,Nat.lt_succ_of_le ((Nat.le_of_lt_succ (t e).isLt).trans
    (Nat.pow_le_pow_left (mean_bounds hh hk e).1 _))⟩

theorem poisson_eq (hz : IsPrimitiveRoot ζ q) (hq : m^5 < q)
    (hh : h < m) (hk : k+1 < m) (hf : Invariant F) :
    poisson ζ q h F = productAverage ζ q h F := by
  rw [poisson_modes,product_modes]
  congr 1
  symm
  refine sum_bij_ne_zero (fun t _ _ ↦ extend hh hk t) (fun _ _ _ ↦ mem_univ _)
    ?_ ?_ (fun _ _ _ ↦ rfl)
  · intro t _ _ u _ _ he
    exact funext fun e ↦ Fin.ext (congrArg (@Fin.val ((target m k h e)^2+1)) (congrFun he e))
  · intro d _ hd
    have hb := wide_bound hz hq hh hk hf (right_ne_zero_of_mul hd)
    exact ⟨fun e ↦ ⟨degree d e,Nat.lt_succ_of_le (hb e)⟩,mem_univ _,hd,rfl⟩

theorem poisson_comparison (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m)
    (hz : IsPrimitiveRoot ζ q) (hq : m^5 < q)
    (hh : h < m) (hk : k+1 < m) (f : Placement m h) :
    (prob m k h : ℂ) =
      (comparison m k h : ℂ) * poisson ζ q h ((region m k).indicator (ratio f)) +
        mass ζ q ((region m k)ᶜ.indicator (integrand f)) := by
  have hf : Invariant ((region m k).indicator (ratio f)) := by
    intro l u hu z
    simp only [Set.indicator,region_stable m k l u hu z,ratio_invariant hh (by omega) f l u hu z]
  rw [poisson_eq hz hq hh hk hf]
  exact region_comparison hm hg hz
    ((Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 3 ≤ 5)).trans_lt hq) hh (by omega) f

end
end
end Sudoku.Rect
