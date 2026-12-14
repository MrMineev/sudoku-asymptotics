module

public import Sudoku.GaugeCover
public import Sudoku.Rectangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A pair of spread lines whenever no close gauge exists

First align every row to the same reference row. Then align each column to
the cheapest column. The total cost of this second rotation bounds its
effect on every individual row.
-/

namespace Sudoku.Mesh
@[expose] public section
open Finset
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {δ : ℝ}

def Aligned (z : Cell m → ℂ) (δ : ℝ) :=
  ∀ i k : Fin m, ∃ a : ℂ, ‖a‖ = 1 ∧ ∑ j, ‖z (i,j) * a - z (k,j)‖ ≤ m * δ

def Spread (z : Cell m → ℂ) (δ : ℝ) :=
  ∃ i k : Fin m, i ≠ k ∧ (m : ℝ)^2 * δ^2 ≤
    ∑ j, ∑ l, defect (permMatrix z) j l i k

private theorem align {i k : Fin m} (hm : 0 < m) (hu : ∀ e, ‖z e‖ = 1)
    (hd : 0 ≤ δ) (h : (∑ j, ∑ l, defect (permMatrix z) j l i k) ≤ (m : ℝ)^2 * δ^2) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∑ j, ‖z (i,j) * a - z (k,j)‖ ≤ m * δ := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ
    (fun j ↦ ∑ l, defect (permMatrix z) j l i k) ⟨⟨0,hm⟩, mem_univ _⟩
  have hn : z (i,j) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let a := z (k,j) / z (i,j)
  refine ⟨a, by simp [a,hu], ?_⟩
  have he (l) : ‖z (i,l) * a - z (k,l)‖ ^ 2 = defect (permMatrix z) j l i k := by
    rw [norm_sub_rev, show z (k,l) - z (i,l) * a =
      (z (i,j) * z (k,l) - z (k,j) * z (i,l)) / z (i,j) by unfold a; field_simp,
      norm_div, hu, div_one]
    rfl
  apply le_of_sq_le_sq _ (by positivity)
  have ht : (∑ l, ‖z (i,l) * a - z (k,l)‖)^2 ≤
      (m : ℝ) * ∑ l, ‖z (i,l) * a - z (k,l)‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m ↦ (1 : ℝ))
      (fun l ↦ ‖z (i,l) * a - z (k,l)‖)
  simp_rw [he] at ht
  have hb := sum_le_sum (s := univ) fun l hl ↦ hj l hl
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  rw [mul_pow]
  exact ht.trans (hb.trans h)

theorem aligned_of_not_spread (hm : 0 < m) (hu : ∀ e, ‖z e‖ = 1)
    (hd : 0 ≤ δ) (h : ¬Spread z δ) : Aligned z δ := by
  intro i k
  by_cases hi : i = k
  · subst k
    exact ⟨1, norm_one, by simp; positivity⟩
  exact align hm hu hd (le_of_not_ge fun ht ↦ h ⟨i,k,hi,ht⟩)

private theorem Aligned.adjust (h : Aligned (flip z) δ) (a b : Fin m → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ j, ‖b j‖ = 1) :
    Aligned (flip (rescale z a b)) δ := by
  intro j l
  obtain ⟨c,hc,ht⟩ := h j l
  refine ⟨c * b l / b j, by simp [hc,hb], ?_⟩
  have hn : b j ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  apply le_trans _ ht
  apply sum_le_sum
  intro i _
  change ‖z (i,j) * a i * b j * (c * b l / b j) - z (i,l) * a i * b l‖ ≤
    ‖z (i,j) * c - z (i,l)‖
  rw [show z (i,j) * a i * b j * (c * b l / b j) - z (i,l) * a i * b l =
    (z (i,j) * c - z (i,l)) * a i * b l by field_simp,
    norm_mul, norm_mul, ha, hb, mul_one, mul_one]

private theorem correct (hm : 0 < m) (hu : ∀ e, ‖z e‖ = 1)
    (hr : ∀ i, ∑ j, ‖z (i,j) - 1‖ ≤ m * δ) (hc : Aligned (flip z) δ) :
    Close z (4*δ) := by
  let f (j) := ∑ i, ‖z (i,j) - 1‖
  obtain ⟨l,_,hl⟩ := exists_min_image univ f ⟨⟨0,hm⟩, mem_univ _⟩
  have hsum : ∑ j, f j ≤ (m : ℝ) * (m * δ) := by
    unfold f; rw [sum_comm]
    exact (sum_le_sum fun i _ ↦ hr i).trans_eq (by simp)
  have hmin : f l ≤ m * δ := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
    exact le_trans (by simp) ((sum_le_sum fun j hj ↦ hl j hj).trans hsum)
  choose b hb ht using fun j ↦ hc j l
  have hcol (j) : ∑ i, ‖z (i,j) * b j - 1‖ ≤ 2 * m * δ := by
    apply (sum_le_sum fun i _ ↦ norm_sub_le_norm_sub_add_norm_sub
      (z (i,j) * b j) (z (i,l)) 1).trans
    rw [sum_add_distrib]
    exact ((add_le_add (ht j) hmin).trans_eq (by ring))
  have hshift : ∑ j, ‖b j - 1‖ ≤ 3 * m * δ := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)
    have he (j) : m * ‖b j - 1‖ ≤ 2 * m * δ + f j := by
      apply le_trans _ (add_le_add (hcol j) le_rfl)
      unfold f
      rw [← sum_add_distrib]
      have hw (i) : ‖b j - 1‖ ≤ ‖z (i,j) * b j - 1‖ + ‖z (i,j) - 1‖ := by
        have hh := norm_sub_le (z (i,j) * b j - 1) (z (i,j) - 1)
        rw [sub_sub_sub_cancel_right, ← mul_sub_one, norm_mul, hu, one_mul] at hh
        exact hh
      simpa using sum_le_sum (s := univ) fun i _ ↦ hw i
    rw [mul_sum]
    apply (sum_le_sum fun j _ ↦ he j).trans
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  refine ⟨1,b,fun _ ↦ norm_one,hb,?_,?_⟩
  · intro i
    simp only [Pi.sub_apply, Pi.one_apply, rescale, mul_one]
    have he (j) : ‖z (i,j) * b j - 1‖ ≤ ‖b j - 1‖ + ‖z (i,j) - 1‖ := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (z (i,j) * b j) (z (i,j)) 1
      rw [← mul_sub_one, norm_mul, hu, one_mul] at hh
      exact hh
    apply (sum_le_sum fun j _ ↦ he j).trans
    rw [sum_add_distrib]; linarith [hr i]
  · intro j
    simp only [Pi.sub_apply, Pi.one_apply, rescale, mul_one]
    linarith [hcol j, sum_nonneg (s := univ) fun i _ ↦ norm_nonneg (z (i,j) * b j - 1)]

theorem spread_or_flip (hm : 0 < m) (hu : ∀ e, ‖z e‖ = 1) (hd : 0 ≤ δ)
    (h : ¬Close z (4*δ)) : Spread z δ ∨ Spread (flip z) δ := by
  by_contra! hn
  let r : Fin m := ⟨0,hm⟩
  choose a ha ht using fun i ↦ aligned_of_not_spread hm hu hd hn.1 i r
  let b (j) := (z (r,j))⁻¹
  have hb (j) : ‖b j‖ = 1 := by simp [b,hu]
  have hr (i) : ∑ j, ‖rescale z a b (i,j) - 1‖ ≤ m * δ := by
    apply le_trans _ (ht i)
    apply sum_le_sum
    intro j _
    have hnz : z (r,j) ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    simp only [rescale, b, ← div_eq_mul_inv, div_sub_one hnz, norm_div, hu, div_one, le_refl]
  have hc := aligned_of_not_spread hm (fun e ↦ hu e.swap : ∀ e, ‖flip z e‖ = 1) hd hn.2
  obtain ⟨c,d,hc',hd',he⟩ := correct hm (fun e ↦ by simp [rescale,hu,ha,hb]) hr
    (hc.adjust a b ha hb)
  rw [rescale_rescale] at he
  exact h ⟨_,_,fun i ↦ by simp [ha,hc'],fun j ↦ by simp [hb,hd'],he⟩

end
end
end Sudoku.Mesh
