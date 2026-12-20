module

public import Sudoku.RectangleQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A gauge with clean pivot lines and small weighted energy -/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k : ℕ} {z : Array m k}

def pivotCost (z : Array m k) (e : Index m k) :=
  ∑ d, (copies m d.1:ℝ) * cross z e d

theorem cross_le (hu : ∀ e, ‖z e‖ = 1) (e d : Index m k) :
    ‖z e * z d - z (d.1,e.2)*z (e.1,d.2)‖ ≤
      ‖z e-1‖ + ‖z d-1‖ + (‖z (d.1,e.2)-1‖ + ‖z (e.1,d.2)-1‖) := by
  have hp (i j) : ‖z i*z j-1‖ ≤ ‖z i-1‖ + ‖z j-1‖ := by
    rw [show z i*z j-1 = (z i-1)*z j+(z j-1) by ring]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,hu,mul_one])
  rw [← sub_sub_sub_cancel_right _ _ 1]
  exact norm_sub_le_of_le (hp _ _) (hp _ _)

theorem cross_square (hu : ∀ e, ‖z e‖ = 1) (e d : Index m k) :
    cross z e d ≤ 4*(‖z e-1‖^2 + ‖z d-1‖^2 +
      (‖z (d.1,e.2)-1‖^2 + ‖z (e.1,d.2)-1‖^2)) := by
  have hs (a b c d : ℝ) : (a+b+(c+d))^2 ≤ 4*(a^2+b^2+(c^2+d^2)) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-(c+d))]
  exact (pow_le_pow_left₀ (norm_nonneg _) (cross_le hu e d) 2).trans (hs _ _ _ _)

def atCell (b : Fin k ↪ Fin m) (e : Cell m) : Index m k := (slot b e.1,e.2)

theorem sum_unfold {R : Type} [Semiring R] (b : Fin k ↪ Fin m) (g : Index m k → R) :
    (∑ i, g (atCell b i)) = ∑ e, (copies m e.1:R) * g e := by
  simp only [Fintype.sum_prod_type,atCell]
  rw [sum_freq (slot b) (fun r ↦ ∑ j, g (r,j))]
  simp only [slot_count,mul_sum]

private theorem interchange (g : Cell m → ℝ) :
    ∑ i : Cell m, ∑ j : Cell m, g (j.1,i.2) = (m:ℝ)^2 * ∑ i, g i := by
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  rw [sum_comm (f := fun c r ↦ g (r,c))]
  ring

theorem pivot_sum_bound (hu : ∀ e, ‖z e‖ = 1) (b : Fin k ↪ Fin m) :
    ∑ i, pivotCost z (atCell b i) ≤ 16*(m:ℝ)^2 * ∑ e, squareCost z e := by
  let g (i) := ‖z (atCell b i)-1‖^2
  have he : ∑ i, g i = ∑ e, squareCost z e := sum_unfold b (fun e ↦ ‖z e-1‖^2)
  have ht (i) : pivotCost z (atCell b i) ≤
      ∑ j, 4*(g i + g j + (g (j.1,i.2) + g (i.1,j.2))) := by
    rw [pivotCost,← sum_unfold b (cross z (atCell b i))]
    exact sum_le_sum fun j _ ↦ cross_square hu _ _
  refine (sum_le_sum (s := univ) fun i _ ↦ ht i).trans_eq ?_
  have h₁ := interchange g
  have h₂ : ∑ i : Cell m, ∑ j : Cell m, g (i.1,j.2) = (m:ℝ)^2 * ∑ i, g i :=
    sum_comm.trans h₁
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← he,h₁,h₂,
    Cell,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

theorem clean_pivot (hm : 0 < m) (hk : k < m) (hu : ∀ e, ‖z e‖ = 1)
    (F : Finset (Index m k)) (hf : 4 * cost F ≤ m) :
    ∃ e, (∀ r, (r,e.2) ∉ F) ∧ (∀ c, (e.1,c) ∉ F) ∧
      pivotCost z e ≤ 64 * ∑ i, squareCost z i := by
  let b := Fin.castLEEmb hk.le
  let T := univ.filter (fun i ↦ atCell b i ∈ F)
  have hT : T.card = cost F := by
    simpa [T,cost] using sum_unfold b (fun e ↦ if e ∈ F then 1 else 0 : Index m k → ℕ)
  let R := (T.image Prod.fst)ᶜ
  let C := (T.image Prod.snd)ᶜ
  have hr : m ≤ 2 * R.card := by
    have ht : (T.image Prod.fst).card ≤ T.card := card_image_le
    unfold R; rw [card_compl,Fintype.card_fin]; omega
  have hc : m ≤ 2 * C.card := by
    have ht : (T.image Prod.snd).card ≤ T.card := card_image_le
    unfold C; rw [card_compl,Fintype.card_fin]; omega
  let S := R ×ˢ C
  have hs : m^2 ≤ 4*S.card := by
    unfold S
    rw [card_product,sq]
    exact (Nat.mul_le_mul hr hc).trans_eq (by ring)
  obtain ⟨i,hi,he⟩ := exists_min_image S (fun j ↦ pivotCost z (atCell b j))
    (card_pos.mp (by have := Nat.pow_pos hm (n := 2); omega))
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
  refine ⟨atCell b i,?_,?_,?_⟩
  · intro r h
    obtain ⟨j,rfl⟩ := slot_onto hk b r
    exact (mem_compl.mp hi₂) (mem_image.mpr ⟨(j,i.2),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  · intro c h
    exact (mem_compl.mp hi₁) (mem_image.mpr ⟨(i.1,c),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
  · have hn (j) : 0 ≤ pivotCost z (atCell b j) := by unfold pivotCost cross; positivity
    have ht := (sum_le_sum (s := S) he).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ hn j)).trans
        (pivot_sum_bound hu b))
    rw [sum_const,nsmul_eq_mul] at ht
    have hs' : (m:ℝ)^2 ≤ 4*S.card := by exact_mod_cast hs
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^2)
    linarith only [ht,mul_le_mul_of_nonneg_right hs' (hn i)]

end
end
end Sudoku.Rect
