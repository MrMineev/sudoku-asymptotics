module

public import Sudoku.RectangleTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Matching probability at the target and the normalized block permanent -/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h : ℕ}

theorem target_pos (hh : h < m) (hk : k < m) (e : Index m k) : 0 < target m k h e := by
  rcases e with ⟨_|i,c⟩
  · exact Nat.sub_pos_of_lt (hh.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  · exact Nat.zero_lt_of_lt hh

theorem coeff_eq (hh : h < m) (hk : k < m) {t : Table m k} (ht : t ∈ tables m k h) :
    coeff h t = fac (target m k h) / fac (counts t) := by
  let μ := target m k h
  have hm : Margins h (counts t) := (mem_filter.mp ht).2
  have he : (∏ e, (μ e : ℂ) ^ counts t e) = ∏ e, (μ e : ℂ) ^ μ e := by
    rw [Fintype.prod_prod_type,Fintype.prod_prod_type]
    apply prod_congr rfl
    intro r _
    have hr : (∑ c, counts t (r,c)) = ∑ c, μ (r,c) := congrFun hm (.inl r)
    cases r <;> simp only [μ,target,prod_pow_eq_pow_sum,hr]
  have hn : (∏ e, (μ e : ℂ) ^ μ e) ≠ 0 := prod_ne_zero_iff.mpr fun e _ ↦
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (target_pos hh hk e).ne')
  simp only [coeff,Mesh.coefficient,prod_div_distrib,prod_mul_distrib,fac]
  rw [he,div_mul_cancel₀ _ hn]

theorem comparison_eq (hh : h < m) (hk : k < m) :
    (comparison m k h : ℂ) = fac (rows m k h) * fac (cols m k h) /
      ((volume m h).factorial * fac (target m k h)) := by
  have hr : fac (rows m k h) =
      ((m*(m*(m-k)-h)).factorial : ℂ) * ((m^2).factorial : ℂ)^k := by
    simp [fac,rows,deg,Fintype.prod_option,target,sq]
  have hc : fac (cols m k h) = ((m^2-h).factorial : ℂ)^m := by
    simp [fac,cols,target_col hh hk]
  have ht : fac (target m k h) =
      ((m*(m-k)-h).factorial : ℂ)^m * (m.factorial : ℂ)^(k*m) := by
    simp [fac,Fintype.prod_prod_type,Fintype.prod_option,target,← pow_mul,mul_comm m k]
  rw [hr,hc,ht,comparison,volume]
  push_cast
  ring

theorem factorial_ne (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem comparison_ne (hh : h < m) (hk : k < m) : (comparison m k h : ℂ) ≠ 0 := by
  rw [comparison_eq hh hk]
  exact div_ne_zero (mul_ne_zero (fac_ne _) (fac_ne _)) (mul_ne_zero (factorial_ne _) (fac_ne _))

theorem psi_eq (hh : h < m) (hk : k < m) (z : Array m k) :
    psi h z = (matrix hh hk z).permanent / (volume m h).factorial := by
  let n : ℂ := (volume m h).factorial
  have hn : n ≠ 0 := factorial_ne _
  apply (eq_div_iff hn).mpr
  apply mul_left_cancel₀ hn
  rw [matrix_tables hh hk z,psi,tablePoly,comparison_eq hh hk,mul_sum,sum_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [coeff_eq hh hk ht]
  unfold n
  field_simp [factorial_ne,fac_ne]

theorem psi_one (hh : h < m) (hk : k < m) : psi h (1 : Array m k) = 1 := by
  rw [psi_eq hh hk,Matrix.permanent]
  simp [matrix,block,Fintype.card_perm,div_self (factorial_ne _)]

end
end
end Sudoku.Rect
