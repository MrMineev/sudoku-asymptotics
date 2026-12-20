module

public import Sudoku.Network

/-! # Contracting a single edge using the norm of a flattening -/

namespace Sudoku.Network
@[expose] public section
open Finset Function
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [DecidableEq I] [Fintype J]

def contract (e : I) (f g : Tensor I J) : Tensor I J :=
  fun x ↦ 𝔼 j, f (update x e j) * g (update x e j)

theorem free_contract {e i : I} {f g : Tensor I J}
    (h : i = e ∨ Free f i ∧ Free g i) : Free (contract e f g) i := by
  intro x j
  by_cases he : i = e
  · simp [he,contract,update_idem]
  obtain ⟨hf,hg⟩ := h.resolve_left he
  simp only [contract,update_comm he,hf _ _,hg _ _]

variable [Fintype I] [Nonempty J]

theorem resample_set (s : Finset I) (f : Tensor I J) :
    (𝔼 y, 𝔼 x, f (s.piecewise x y)) = 𝔼 y, f y := by
  let p (z : (I → J) × (I → J)) :=
    (s.piecewise z.2 z.1, s.piecewise z.1 z.2)
  have hp : Involutive p := by
    intro z
    ext i <;> by_cases hi : i ∈ s <;> simp [p,hi]
  conv_rhs => arg 2; ext y; rw [← Fintype.expect_const (ι := I → J) (f y)]
  rw [← expect_product',← expect_product',univ_product_univ]
  exact Fintype.expect_bijective p hp.bijective _ _ (fun _ ↦ rfl)

/-- The map out of the single coordinate `e` has operator norm at most `a`. -/
def FlatBound (f : Tensor I J) (e : I) (a : ℝ) : Prop :=
  ∀ u : J → ℝ, (𝔼 x, (𝔼 j, f (update x e j) * u j)^2) ≤ a^2 * 𝔼 j, u j ^ 2

theorem rms_contract {f g : Tensor I J} {e : I} {a : ℝ}
    (ha : 0 ≤ a) (hf : FlatBound f e a)
    (h : ∀ i ≠ e, Free f i ∨ Free g i) :
    rms (contract e f g) ≤ a * rms g := by
  let s := univ.filter fun i ↦ i ≠ e ∧ ¬Free f i
  have split (x y : I → J) : contract e f g (s.piecewise x y) =
      𝔼 j, f (update x e j) * g (update y e j) := by
    apply expect_congr rfl
    intro j _
    have h₁ (i) (hi : i ∈ (insert e s)ᶜ) : Free f i := by
      simp [s] at hi
      exact hi.2 hi.1
    have h₂ (i) (hi : i ∈ s) : Free g i := by
      obtain ⟨_,hne,hn⟩ := mem_filter.mp hi
      exact (h i hne).resolve_left hn
    have he : update (s.piecewise x y) e j =
        (insert e s)ᶜ.piecewise (update y e j) (update x e j) := by
      ext i
      by_cases hi : i = e
      · simp [hi]
      by_cases hs : i ∈ s <;> simp [hs,hi]
    have he' : update (s.piecewise x y) e j =
        s.piecewise (update x e j) (update y e j) := by
      ext i
      by_cases hi : i = e
      · simp [hi,s]
      by_cases hs : i ∈ s <;> simp [hs,hi]
    rw [he,Free.piece h₁,← he,he',Free.piece h₂]
  apply le_of_sq_le_sq _ (mul_nonneg ha (rms_nonneg _))
  rw [rms_sq,mul_pow,rms_sq,← resample_set s (fun x ↦ contract e f g x ^ 2)]
  calc
    _ ≤ 𝔼 y, a^2 * 𝔼 j, g (update y e j) ^ 2 := by
      apply expect_le_expect
      intro y _
      simp_rw [split]
      exact hf (fun j ↦ g (update y e j))
    _ = _ := by rw [← mul_expect,resample e (fun x ↦ g x ^ 2)]

end
end
end Sudoku.Network
