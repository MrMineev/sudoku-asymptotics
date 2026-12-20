module

public import Sudoku.OrderedSupport
import Mathlib.Tactic.IntervalCases

/-! # Multiplicity vectors on an ordered support of at most three cells -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section
variable {k n : ℕ}

def shapes : (k n : ℕ) → Finset (Fin n → Fin k)
  | 1, n => if 2 ≤ n then {fun _ ↦ 0} else ∅
  | 2, 4 => {![0,0,1,1]}
  | 2, 5 => {![0,0,1,1,1], ![0,0,0,1,1]}
  | 2, 6 => {![0,0,1,1,1,1], ![0,0,0,1,1,1], ![0,0,0,0,1,1]}
  | 3, 6 => {![0,0,1,1,2,2]}
  | _, _ => ∅

theorem shapes_inj (hk : k ∈ Icc 1 3) (hn : n ∈ Icc 1 6) :
    Set.InjOn (multiplicityAt (n := n) (J := Fin k)) ↑(shapes k n) := by
  obtain ⟨a,b⟩ := mem_Icc.mp hk
  obtain ⟨c,d⟩ := mem_Icc.mp hn
  interval_cases k <;> interval_cases n <;>
    simp [shapes,Set.InjOn,or_imp,forall_and] <;> decide

theorem shapes_cover (hk : k ∈ Icc 1 3) (hn : n ∈ Icc 1 6)
    (x : Fin k → ℕ) (hx : ∑ i, x i = n) :
    (∀ i, 2 ≤ x i) ↔ x ∈ (shapes k n).image multiplicityAt := by
  obtain ⟨a,b⟩ := mem_Icc.mp hk
  obtain ⟨c,d⟩ := mem_Icc.mp hn
  interval_cases k <;> interval_cases n <;>
    simp [shapes,Fin.forall_fin_succ,funext_iff,multiplicityAt,card_filter,
      Fin.sum_univ_succ,-sum_boole] at hx ⊢ <;> omega

theorem sum_shapes (hk : k ∈ Icc 1 3) (hn : n ∈ Icc 1 6)
    (f : (Fin n → Fin k) → ℂ) (hf : ∀ z (σ : Perm (Fin n)), f (z ∘ σ) = f z) :
    (∑ z with denseWord z, f z) =
      ∑ z ∈ shapes k n, (n.factorial : ℂ) / orderFactor z * f z := by
  have he (z : Fin n → Fin k) : denseWord z ↔
      multiplicityAt z ∈ (shapes k n).image multiplicityAt := by
    apply shapes_cover hk hn
    simpa [multiplicityAt] using sum_fiberwise univ z (fun _ ↦ (1:ℕ))
  simp_rw [← sum_rearrangements _ f (hf _)]
  rw [← sum_image (f := fun x ↦ ∑ z with multiplicityAt z = x, f z)
    (shapes_inj hk hn),sum_fiberwise_eq_sum_filter]
  exact sum_congr (by ext; simp [he]) fun _ _ ↦ rfl

end
end
end Sudoku.Mesh
