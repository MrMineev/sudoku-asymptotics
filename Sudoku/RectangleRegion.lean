module

public import Sudoku.RectangleSparse
public import Sudoku.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The comparison region modulo row and column scalings -/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {z : Array m k} {ζ : ℂ}

def gauge (a : Line m k → ℂ) (z : Array m k) : Array m k :=
  fun e ↦ z e * ∏ l, if through l e then a l else 1

theorem gauge_shift (a : Line m k → ℂ) (l : Line m k) (u : ℂ) (z : Array m k) :
    gauge a (shift l u z) = gauge (Function.update a l (u * a l)) z := by
  funext e
  rw [gauge,shift,gauge,mul_assoc]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ l),← mul_prod_erase _ (fun j ↦
    if through j e then Function.update a l (u*a l) j else 1) (mem_univ l),← mul_assoc]
  congr 1
  · by_cases he : through l e <;> simp [he]
  · exact prod_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]

theorem gauge_stable {S : Set (Array m k)} (hs : Stable S)
    (a : Line m k → ℂ) (ha : ∀ l, a l ≠ 0) : gauge a z ∈ S ↔ z ∈ S := by
  suffices ∀ T : Finset (Line m k), (fun e ↦ z e * ∏ l ∈ T,
      if through l e then a l else 1) ∈ S ↔ z ∈ S from this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert l T hl ih =>
    let w : Array m k := fun e ↦ z e * ∏ j ∈ T, if through j e then a j else 1
    have he : (fun e ↦ z e * ∏ j ∈ insert l T, if through j e then a j else 1) =
        shift l (a l) w := by
      funext e
      simp only [shift,w,prod_insert hl,mul_assoc]
      rw [mul_comm (if through l e then a l else 1)]
    rw [he,hs l (a l) (ha l)]
    exact ih

def region (m k : ℕ) : Set (Array m k) :=
  {z | ∃ a : Line m k → ℂ, (∀ l, a l ≠ 0) ∧ (∀ e, ‖gauge a z e‖ = 1) ∧
    Disc (Mesh.radius m) (Mesh.cutoff m) (gauge a z)}

theorem region_stable (m k : ℕ) : Stable (region m k) := by
  have he (l : Line m k) (u : ℂ) (hu : u ≠ 0) (z : Array m k)
      (hz : shift l u z ∈ region m k) : z ∈ region m k := by
    obtain ⟨a,ha,hb,hc⟩ := hz
    rw [gauge_shift] at hb hc
    refine ⟨_,?_,hb,hc⟩
    intro j
    by_cases hj : j = l
    · subst j; simpa using mul_ne_zero hu (ha l)
    · simpa [hj] using ha j
  intro l u hu z
  refine ⟨he l u hu z,fun hz ↦ he l u⁻¹ (inv_ne_zero hu) _ ?_⟩
  convert hz using 1
  funext e
  by_cases ht : through l e <;> simp [shift,ht,hu]

theorem region_nonzero (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m) (hh : h < m) (hk : k < m)
    (f : Placement m h) (hz : z ∈ region m k) : generating f z ≠ 0 ∧ psi h z ≠ 0 := by
  obtain ⟨a,ha,_,hd⟩ := hz
  have hs : Stable {w : Array m k | generating f w ≠ 0 ∧ psi h w ≠ 0} := by
    intro l u hu w
    simp [generating_shift hh hk,psi_shift,hu]
  have hr : 0 ≤ Mesh.radius m := by
    have hp : 0 < Mesh.growth m := by linarith
    unfold Mesh.radius; positivity
  apply (gauge_stable hs a ha).mp
  apply hd.nonzero hm hh hk hr _ f
  have ht := Mesh.cutoff_small hg
  simp only [div_eq_mul_inv] at ht ⊢
  linarith

theorem region_comparison (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m)
    (hz : IsPrimitiveRoot ζ q) (hq : m^3 < q)
    (hh : h < m) (hk : k < m) (f : Placement m h) :
    (prob m k h : ℂ) =
      (comparison m k h : ℂ) * productAverage ζ q h ((region m k).indicator (ratio f)) +
        mass ζ q ((region m k)ᶜ.indicator (integrand f)) :=
  stack_comparison hz hq hh hk f _ (region_stable m k)
    (fun _ he ↦ (region_nonzero hm hg hh hk f he).2)

end
end
end Sudoku.Rect
