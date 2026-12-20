module

public import Sudoku.ResponseGram

/-! # Grouping the balanced inputs by their requested letters -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset SymbolAction
open scoped Classical
noncomputable section
variable {m : ℕ}

def trim (d : Fin m) (S : Positions m) (y : X m) : Word m :=
  fun s ↦ if s ∈ S then y.val s else d

def restrict (d : Fin m) (p : Mask m) (y : Labels m) : Words m :=
  fun i ↦ trim d (p i) (y i)

def inputs (d : Fin m) (S : Positions m) (u : Word m) :=
  univ.filter fun y ↦ trim d S y = u

def grouped (d : Fin m) (S : Positions m) (u v : Word m) :=
  ∑ x ∈ inputs d S u, ∑ y ∈ inputs d S v, |rowGram S x y|

theorem grouped_nn (d : Fin m) (S : Positions m) (u v : Word m) :
    0 ≤ grouped d S u v := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

theorem grouped_pinned (d : Fin m) (p : Mask m) :
    Pinned d p (fun i ↦ grouped d (p i)) := by
  intro i u v h s hs
  obtain ⟨x,hx,hx'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y,hy,_⟩ := exists_ne_zero_of_sum_ne_zero hx'
  rw [← (mem_filter.mp hx).2,← (mem_filter.mp hy).2]
  simp [trim,hs]

theorem restrict_inputs (d : Fin m) (p : Mask m) (u : Words m) :
    (univ.filter fun x ↦ restrict d p x = u) =
      Fintype.piFinset (fun i ↦ inputs d (p i) (u i)) := by
  ext x
  simp [restrict,inputs,funext_iff]

theorem grouped_sum (d : Fin m) (p : Mask m) (F : Words m → Words m → ℝ) :
    ∑ x, ∑ y, F (restrict d p x) (restrict d p y) * (∏ i, |rowGram (p i) (x i) (y i)|) =
      ∑ u, ∑ v, F u v * (∏ i, grouped d (p i) (u i) (v i)) := by
  rw [← sum_fiberwise univ (restrict d p)]
  apply sum_congr rfl
  intro u _
  conv_lhs =>
    enter [2,x]
    rw [← sum_fiberwise univ (restrict d p)]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have he : ∏ i, grouped d (p i) (u i) (v i) =
      ∑ x with restrict d p x = u, ∑ y with restrict d p y = v,
        ∏ i, |rowGram (p i) (x i) (y i)| := by
    simp only [restrict_inputs,grouped,prod_univ_sum]
  rw [he,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2]

theorem solo_local {I : Finset (Fin m)} {u v : Fin m → Fin m}
    (h : ∀ i ∈ I, u i = v i) (f : Fin m → ℝ) :
    soloProduct f I u = soloProduct f I v := by
  have he : solos I u = solos I v := by
    apply filter_congr
    intro i hi
    rw [h i hi]
    exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [h j hj]
  rw [soloProduct,soloProduct,he]
  exact prod_congr rfl fun i hi ↦ congrArg f (h i (mem_filter.mp hi).1)

theorem restrict_factors (d : Fin m) (p : Mask m) (δ : ℝ) (z : Cell m → ℂ) (x : Labels m) :
    factors p (fun s ↦ letterWeight δ (centreScale δ) z (active p s).card) (restrict d p x) =
      requestWeight δ z p x := by
  apply prod_congr rfl
  intro s _
  apply solo_local
  intro i hi
  simp [restrict,trim,requests,(mem_filter.mp hi).2]

end
end
end Sudoku.Network.Letters
