module

public import Sudoku.RectangleVariation
public import Sudoku.DiscMinor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unique-letter expansion on a restricted alphabet -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Real
open scoped Classical
noncomputable section
variable {m n : ℕ} {I : Finset (Fin m)} {v : Fin m → Fin m}
  {col : Fin m → Fin n} {row : Fin n ↪ Fin m} {back : Fin n → Fin m}
  {W : Fin m → ℝ} {w : ℝ}

def links (I : Finset (Fin m)) (v : Fin m → Fin m)
    (col : Fin m → Fin n) (row : Fin n ↪ Fin m) (back : Fin n → Fin m)
    (W : Fin m → ℝ) : Plan n where
  marks := I.image col
  link r l := back l ∈ solos I v ∧ col (back l) = l ∧ row r = v (back l)
  gain l := W (v (back l))
  marked e := mem_image.mpr ⟨_,(mem_filter.mp e.1).1,e.2.1⟩
  row a b := by
    have he := (mem_filter.mp b.1).2 _ (mem_filter.mp a.1).1 (a.2.2.symm.trans b.2.2)
    exact a.2.1.symm.trans ((congrArg col he).trans b.2.1)
  col a b := row.injective (a.2.2.trans b.2.2.symm)

def restricted (row : Fin n ↪ Fin m) (W : Fin m → ℝ) (u : Fin m) :=
  if u ∈ Set.range row then W u else 1

theorem image_count (hc : ∀ j ∈ I, back (col j) = j) : (I.image col).card = I.card :=
  card_image_of_injOn fun i hi j hj e ↦ (hc i hi).symm.trans ((congrArg back e).trans (hc j hj))

theorem links_cost (hc : ∀ j ∈ I, back (col j) = j) (v : Fin m → Fin m)
    (row : Fin n ↪ Fin m) (W : Fin m → ℝ) (C : ℝ) :
    (links I v col row back W).cost C =
      C^I.card * soloProduct (restricted row W) I v := by
  let P := links I v col row back W
  have he (j) (hj : j ∈ I) : P.price C (col j) =
      C * if j ∈ solos I v then restricted row W (v j) else 1 := by
    have hmem : col j ∈ P.marks := mem_image_of_mem col hj
    by_cases hs : j ∈ solos I v ∧ v j ∈ Set.range row
    · obtain ⟨r,hr⟩ := hs.2
      have hl : P.link r (col j) := by simp [P,links,hc j hj,hs.1,hr]
      rw [Plan.price_link C hl,ite_eq_left hs.1,restricted,ite_eq_left hs.2]
      simp only [P,links,hc j hj]
    have hn (r) : ¬ P.link r (col j) := by
      simp only [P,links,hc j hj]
      exact fun h ↦ hs ⟨h.1,r,h.2.2⟩
    rw [Plan.price_free C hn,ite_eq_left hmem,restricted]
    split_ifs <;> first | simp | tauto
  change ∏ j, P.price C j = _
  rw [← prod_subset (subset_univ (I.image col)) (f := P.price C) (by
    intro j _ hj
    have h : j ∉ P.marks := hj
    rw [Plan.price_free C (fun _ e ↦ h (P.marked e)),ite_eq_right h]),
    prod_image (show Set.InjOn col I from fun i hi j hj e ↦
      (hc i hi).symm.trans ((congrArg back e).trans (hc j hj))),
    prod_congr rfl he,prod_mul_distrib,prod_const,← prod_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr (show solos I v ⊆ I from filter_subset _ _)]
  rfl

theorem links_bound {A B : Square ℂ n} (hc : ∀ j ∈ I, back (col j) = j)
    (hw : 0 < w) (hn : (n:ℝ) ≤ 1024*w) (hi : 0 < I.card)
    (hg : ∀ y, √(I.card / w) ≤ W y)
    (ha : ∀ i j, ‖A i j‖ ≤ 1024) (hb : Replaces A B (I.image col) 1024)
    (ho : ∀ j ∈ I, ∀ r, row r ≠ v j → w * ‖B r (col j)‖ ≤ 1)
    (hm : (I.card:ℝ) ≤ w → ∀ j ∈ I, ∀ r, row r = v j →
      w * ‖∑ i, B i (col j)‖ + 2*I.card ≤ 1024*w*W (v j))
    (hs : ∀ j ∈ I, ∀ r, row r = v j → Plan.variation A r ≤ 1024*w^2*W (v j)) :
    ‖B.permanent‖ ≤ Sudoku.envelope w A * (Plan.constant 1024 / w)^I.card *
      soloProduct (restricted row W) I v := by
  let P := links I v col row back W
  have hcard : P.marks.card = I.card := image_count hc
  have hp : 0 < √(I.card / w) := by positivity
  by_cases hf : (I.card:ℝ) ≤ w
  · have hh : √(I.card / w) ≤ 1 := by
      rw [sqrt_le_iff]; exact ⟨by norm_num,by rw [one_pow,div_le_iff₀ hw,one_mul]; exact hf⟩
    have he (j) (hj : j ∈ P.marks) (r) :
        ‖amplify w B P.marks r j‖ = w * ‖B r j‖ := by simp [amplify,hj,abs_of_pos hw]
    have t : P.Control A (amplify w B P.marks) w √(I.card / w) 1024 0 := by
      refine ⟨⟨hw,hp,hh,by norm_num,hn,?_,fun j ↦ hg _⟩,ha,⟨?_,?_⟩,?_,?_,?_,?_⟩
      · rw [hcard,sq_sqrt (by positivity),mul_div_cancel₀ _ hw.ne']
      · intro j hj i
        simp [amplify,hj,hb.1 j hj i]
      · intro j hj
        simp only [he j hj,← mul_sum]
        rw [mul_comm (1024:ℝ)]
        exact mul_le_mul_of_nonneg_left (hb.2 j hj) hw.le
      · intro i j e r hr
        rw [he j (P.marked e)]
        have hu := ho _ (mem_filter.mp e.1).1 r (fun h ↦ hr (row.injective (h.trans e.2.2.symm)))
        rwa [e.2.1] at hu
      · intro i j e l hl hne
        rw [he l hl]
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
        exact ho u hu i fun h ↦ hne ((congrArg col
          ((mem_filter.mp e.1).2 u hu (h.symm.trans e.2.2))).trans e.2.1)
      · intro i j e
        have hj := P.marked e
        simp only [amplify,Matrix.of_apply,ite_eq_left hj,← mul_sum,norm_mul,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,add_zero,hcard]
        have hu := hm hf _ (mem_filter.mp e.1).1 i e.2.2
        rw [e.2.1] at hu
        exact hu
      · intro i j e
        exact hs _ (mem_filter.mp e.1).1 i e.2.2
    have hu := t.permanent
    rw [amplify_perm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,
      hcard,show P.cost _ = _ from links_cost hc v row W (Plan.constant 1024)] at hu
    apply le_of_mul_le_mul_left _ (pow_pos hw I.card)
    apply hu.trans_eq
    rw [div_pow]
    field_simp
  have hu := hb.bound hw (by norm_num)
  rw [image_count hc] at hu
  have ht : 1 ≤ soloProduct (restricted row W) I v := by
    apply one_le_prod₀
    intro j _
    unfold restricted
    split
    · exact le_trans (by rw [one_le_sqrt,le_div_iff₀ hw,one_mul]; exact (not_le.mp hf).le)
        (hg _)
    exact le_rfl
  apply hu.trans
  apply le_trans _ (le_mul_of_one_le_right (mul_nonneg (envelope_nonneg _ _)
    (pow_nonneg (div_nonneg (by norm_num [Plan.constant]) hw.le) _)) ht)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by norm_num [Plan.constant]) hw.le) _) (envelope_nonneg _ _)

end
end
end Sudoku.Rect.Stack
