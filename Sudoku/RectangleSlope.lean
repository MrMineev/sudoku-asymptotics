module

public import Sudoku.RectangleResponse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted logarithmic slope on the sparse rectangle region -/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h K : ℕ} {f : Placement m h} {s : Symbol m} {ρ L : ℝ}
  {z : ℝ → Array m k} {v : Array m k} {t : ℝ}

theorem factor_view (b : Fin k ↪ Allowed f s) (w : Array m k) :
    factor f s w = (permMatrix (w ∘ view b)).permanent / (size f s).factorial := by
  rw [factor_eq b]
  congr 1
  let a := number f s
  rw [Matrix.permanent,Matrix.permanent,← Equiv.sum_comp a.permCongr
    (fun σ ↦ ∏ i, expanded b w (σ i) i)]
  apply sum_congr rfl
  intro σ _
  rw [← Equiv.prod_comp a (fun i ↦ expanded b w (a.permCongr σ i) i)]
  simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem drift_deriv (hh : h < m) (hk : k < m) (b : Draw f k)
    (hv : ∀ e, HasDerivAt (fun x ↦ z x e) (v e) t)
    (hn : generating f (z t) ≠ 0 ∧ psi h (z t) ≠ 0) :
    HasDerivAt (fun x ↦ ratio f (z x)) (ratio f (z t) * drift b hh hk (z t) v) t := by
  let p (s) := response (permMatrix (z t ∘ view (b s))) (permMatrix (v ∘ view (b s)))
  let q := response (matrix hh hk (z t)) (matrix hh hk v)
  have hp (s) : HasDerivAt (fun x ↦ factor f s (z x)) (factor f s (z t)*p s) t := by
    have ht := hn.1
    rw [generating_product,prod_ne_zero_iff] at ht
    have hu := ht s (mem_univ s)
    rw [factor_view (b s)] at hu
    have hd := permanent_derivative (A := fun x ↦ permMatrix (z x ∘ view (b s)))
      (V := permMatrix (v ∘ view (b s))) (fun i j ↦ hv (view (b s) (j,i)))
      (div_ne_zero_iff.mp hu).1
    simp only [factor_view (b s)]
    simpa only [p,mul_div_right_comm] using hd.div_const ((size f s).factorial:ℂ)
  have hg : HasDerivAt (fun x ↦ generating f (z x)) (generating f (z t)*∑ s, p s) t := by
    simp only [generating_product]
    apply (HasDerivAt.fun_finsetProd (u := univ) (fun s _ ↦ hp s)).congr_deriv
    rw [mul_sum]
    exact sum_congr rfl fun i hi ↦ by rw [smul_eq_mul,← mul_assoc,prod_erase_mul _ _ hi]
  have hq : HasDerivAt (fun x ↦ psi h (z x)) (psi h (z t)*q) t := by
    have ht := hn.2
    rw [psi_eq hh hk] at ht
    have hd := permanent_derivative (A := fun x ↦ matrix hh hk (z x))
      (V := matrix hh hk v) (fun i j ↦ hv (label (rowEquiv hh hk) j,label (colEquiv hh hk) i))
      (div_ne_zero_iff.mp ht).1
    simp only [psi_eq hh hk]
    simpa only [q,mul_div_right_comm] using hd.div_const ((volume m h).factorial:ℂ)
  apply (hg.fun_div hq hn.2).congr_deriv
  unfold ratio drift p q
  field_simp [hn.2]

theorem weighted_gauge (a : Line m k → ℂ) (ha : ∀ l, ‖a l‖ ≤ 5/4) (v : Array m k) :
    weighted (gauge a v) ≤ 2 * weighted v := by
  rw [weighted,weighted,mul_sum]
  apply sum_le_sum
  intro e _
  rw [gauge_apply,mul_assoc,norm_mul,norm_mul,mul_left_comm (2:ℝ),mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (mul_le_mul (ha _) (ha _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem slope (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (hr : 0 ≤ ρ)
    (hs : ρ + 6*K/m ≤ 1/100000) (hz : Disc ρ K (z t))
    (hl : 0 ≤ L) (he : ∀ e, ‖z t e - 1‖ ≤ L)
    (hv : ∀ e, HasDerivAt (fun x ↦ z x e) (v e) t) (b : Draw f k) :
    ‖drift b hh hk (z t) v‖ ≤ 4000000 * (2*L + 9*(ρ + 6*K/m)) * weighted v := by
  let d := ρ + 6*K/m
  have hd : 0 ≤ d := by unfold d; positivity
  let i := Fin.castLEEmb hk.le
  obtain ⟨a,ha,hu,hc⟩ := scale_array hk hd hs i (hz.unfold_bound hr hk i) he
  have hn := hz.nonzero hm hh hk hr (by linarith) f
  have ht : ratio f (z t) ≠ 0 := div_ne_zero hn.1 hn.2
  have hi := (ratio_invariant hh hk f).gauge_eq a ha
  have hn' : generating f (gauge a (z t)) ≠ 0 ∧ psi h (gauge a (z t)) ≠ 0 :=
    div_ne_zero_iff.mp (show ratio f (gauge a (z t)) ≠ 0 by rw [hi]; exact ht)
  have hv' (e) : HasDerivAt (fun x ↦ gauge a (z x) e) (gauge a v e) t := by
    simp only [gauge_apply]
    exact ((hv e).mul_const _).mul_const _
  have h₂ := drift_deriv (z := fun x ↦ gauge a (z x)) (v := gauge a v) hh hk b hv' hn'
  simp only [hi] at h₂
  rw [mul_left_cancel₀ ht ((drift_deriv hh hk b hv hn).unique h₂)]
  apply (hc.drift_bound hm hh hk (by positivity) b _).trans
  exact (mul_le_mul_of_nonneg_left (weighted_gauge a hu v)
    (by positivity : 0 ≤ 2000000 * (2*L + 9*d))).trans_eq (by unfold d; ring)

end
end
end Sudoku.Rect
