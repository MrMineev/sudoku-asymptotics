module

public import Sudoku.RectangleNetwork

/-! # Expansion against independent weighted stack samples -/

namespace Sudoku.Rect
@[expose] public section
open Network Finset
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ} {Z : Type} [Fintype Z]

def responses (R : Fin m → Z → X m → ℝ) (P : Z → ℝ) : Moments m :=
  fun S x ↦ 𝔼 z, P z * ∏ i ∈ S, R i z (x i)

def interact (R : Fin m → Z → X m → ℝ) (i : Fin m) (w : X m) (z : Z) :=
  𝔼 t, polar m false w t * R i z t

variable (R : Fin m → Z → X m → ℝ) (P : Fin m → Z → ℝ)

theorem column_product (E : Finset (Cell m)) (F : Cell m → ℝ) :
    ∏ e ∈ E, F e = ∏ j, ∏ i ∈ neighbours Prod.snd Prod.fst E j, F (i,j) := by
  rw [← prod_fiberwise_of_maps_to (s := E) (g := Prod.snd) (t := univ)
    (fun _ _ ↦ mem_univ _)]
  apply prod_congr rfl
  intro j _
  unfold neighbours
  rw [prod_image]
  · exact prod_congr rfl fun e h ↦ by rw [← (mem_filter.mp h).2]
  · exact fun _ he _ hf h ↦ Prod.ext h ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)

theorem stack_mean (hn : ∀ j, 𝔼 z, P j z = 1)
    (E : Finset (Cell m)) (x : Cell m → X m) :
    (𝔼 y : Fin m → Z, (∏ j, P j (y j)) * ∏ e ∈ E, R e.1 (y e.2) (x e)) =
      ∏ j ∈ E.image Prod.snd, stackVertex (responses R ∘ P) E j x := by
  simp_rw [column_product E,← prod_mul_distrib]
  rw [← prod_mean (fun j z ↦ P j z * ∏ i ∈ neighbours Prod.snd Prod.fst E j, R i z (x (i,j)))]
  symm
  apply prod_subset (subset_univ _)
  intro j _ hj
  have he : neighbours Prod.snd Prod.fst E j = ∅ := by
    have : (E.filter fun e ↦ e.2 = j) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun e h ↦ hj (mem_image.mpr ⟨e,mem_filter.mp h⟩)
    rw [neighbours,this,image_empty]
  simp [stackVertex,responses,he,hn]

theorem expand_term [NeZero m] (hn : ∀ j, 𝔼 z, P j z = 1)
    (E : Finset (Cell m)) :
    (𝔼 s : Side m, 𝔼 y : Fin m → Z, (∏ j, P j (y j)) *
      ∏ e ∈ E, interact R e.1 ((s e.1).val e.2) (y e.2)) =
      networkTerm (responses R ∘ P) E := by
  have := words_nonempty m
  have h (s : Side m) (y : Fin m → Z) :
      (∏ j, P j (y j)) * (∏ e ∈ E, interact R e.1 ((s e.1).val e.2) (y e.2)) =
        𝔼 x : Cell m → X m, (∏ e ∈ E, polar m false ((s e.1).val e.2) (x e)) *
          ((∏ j, P j (y j)) * ∏ e ∈ E, R e.1 (y e.2) (x e)) := by
    unfold interact
    rw [prod_mean_on E (fun e t ↦ polar m false ((s e.1).val e.2) t * R e.1 (y e.2) t),
      mul_expect]
    exact expect_congr rfl fun x _ ↦ by rw [prod_mul_distrib,mul_left_comm]
  simp_rw [h]
  conv_lhs => arg 2; ext s; rw [expect_comm]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  exact (Fintype.expect_mul_expect
    (fun s : Side m ↦ ∏ e ∈ E, polar m false ((s e.1).val e.2) (x e))
    (fun y : Fin m → Z ↦ (∏ j, P j (y j)) * ∏ e ∈ E, R e.1 (y e.2) (x e))).symm.trans
    (congrArg₂ (· * ·) (side_mean (Network.row m) (polar m false) E x) (stack_mean R P hn E x))

theorem expand_network [NeZero m] (hn : ∀ j, 𝔼 z, P j z = 1) :
    (𝔼 s : Side m, ∏ j, 𝔼 z, P j z *
      ∏ i, (1 + interact R i ((s i).val j) z)) = networkSum (responses R ∘ P) := by
  have h (s : Side m) (y : Fin m → Z) :
      (∏ j, ∏ i, (1 + interact R i ((s i).val j) (y j))) =
        ∏ e : Cell m, (1 + interact R e.1 ((s e.1).val e.2) (y e.2)) := by
    rw [← univ_product_univ,prod_product_right]
  conv_lhs => arg 2; ext s; rw [prod_mean (fun j z ↦ P j z * ∏ i, (1 + interact R i ((s i).val j) z))]
  simp only [prod_mul_distrib,h]
  simp only [prod_one_add,mul_sum,expect_sum_comm]
  exact sum_congr rfl fun E _ ↦ expand_term R P hn E

end
end
end Sudoku.Rect
