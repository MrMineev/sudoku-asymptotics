module

public import Sudoku.RatioResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transfer of the logarithmic derivative through a fixed scaling

At each point of a path, freeze the factors there and apply them to the
entire path. Invariance then identifies the two derivatives without needing
any regularity of the choice of factors.
-/

namespace Sudoku
@[expose] public section
open Finset
noncomputable section
variable {m : ℕ} {δ : ℝ} {z : Cell m → ℂ} {a b : Fin m → ℂ}

theorem Scaled.lineBound (h : Scaled z δ a b) (hs : δ ≤ 1 / 45056)
    (hz : LineBound (z - 1) δ) :
    LineBound (rescale z a b - 1) (1 / 4096) := by
  have ht (p : Fin m → Cell m) (hp : ∑ i, ‖(z - 1) (p i)‖ ≤ (m : ℝ) * δ) :
      ∑ i, ‖(rescale z a b - 1) (p i)‖ ≤ (m : ℝ) * (1 / 4096) := by
    simp only [Pi.sub_apply, Pi.one_apply] at hp ⊢
    apply (sum_le_sum (s := univ) fun i _ ↦ h.deviation (by linarith) (p i)).trans
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]
  exact ⟨fun i ↦ ht (fun j ↦ (i,j)) (hz.rows i), fun j ↦ ht (fun i ↦ (i,j)) (hz.cols j)⟩

theorem Scaled.direction (h : Scaled z δ a b) (hs : δ ≤ 1 / 100) (v : Cell m → ℂ) :
    ∑ e, ‖rescale v a b e‖ ≤ 2 * ∑ e, ‖v e‖ := by
  have hu (w : ℂ) (hw : ‖w - 1‖ ≤ 4 * δ) : ‖w‖ ≤ 5 / 4 := by
    have ht := norm_le_norm_sub_add w 1
    rw [norm_one] at ht
    linarith
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  rw [rescale, mul_assoc, norm_mul, norm_mul, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (mul_le_mul (hu _ (h.left e.1)) (hu _ (h.right e.2))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

def PoleFree (z : Cell m → ℂ) : Prop :=
  (permMatrix z).permanent ≠ 0 ∧ (blockSquare z).permanent ≠ 0

theorem PoleFree.ratio_ne (h : PoleFree z) : comparisonRatio z ≠ 0 := by
  have hb := h.2
  rw [blockSquare_permanent] at hb
  exact div_ne_zero (pow_ne_zero _ (div_ne_zero h.1
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
    (div_ne_zero hb (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

theorem Scaled.slope {f : ℝ → Cell m → ℂ} {v : Cell m → ℂ} {t : ℝ} {L : ℝ}
    (h : Scaled (f t) δ a b) (hm : 0 < m) (hs : δ ≤ 1/45056) (hl : 0 ≤ L)
    (hp : PoleFree (f t)) (hbnd : LineBound (f t - 1) δ)
    (he : ∀ e, ‖rescale (f t) a b e - 1‖ ≤ L)
    (hv : ∀ e, HasDerivAt (fun s ↦ f s e) (v e) t) :
    ‖ratioResponse (f t) v‖ ≤ 786432 * L * ∑ e, ‖v e‖ := by
  have hs' : δ ≤ 1 / 100 := by linarith
  obtain ⟨ha, hb⟩ := h.nonzero hs'
  have hreg := regular_pair ⟨h.rows, h.cols⟩ he (h.lineBound hs hbnd)
  have h₁ := ratio_deriv hv hp.1 hp.2
  have h₂ := ratio_deriv (f := fun s ↦ rescale (f s) a b) (v := rescale v a b)
    (fun e ↦ ((hv e).mul_const (a e.1)).mul_const (b e.2)) hreg.1.nonzero hreg.2.nonzero
  simp only [ratio_invariant m _ a b ha hb] at h₂
  rw [mul_left_cancel₀ hp.ratio_ne (h₁.unique h₂)]
  apply (ratioResponse_linear hm hl hreg.1 hreg.2 _).trans
  exact (mul_le_mul_of_nonneg_left (h.direction hs' v)
    (by positivity : 0 ≤ 393216 * L)).trans_eq (by ring)

theorem exceptional_slope {f : ℝ → Cell m → ℂ} {v : Cell m → ℂ} {t : ℝ}
    (hm : 0 < m) (hd : 0 ≤ δ) (F : Finset (Cell m))
    (hs : δ + 3 * F.card / (m : ℝ) ≤ 1 / 45056)
    (hnear : ∀ e ∉ F, ‖f t e - 1‖ ≤ δ) (hfar : ∀ e ∈ F, ‖f t e‖ ≤ 11 / 10)
    (hv : ∀ e, HasDerivAt (fun s ↦ f s e) (v e) t) :
    PoleFree (f t) ∧ ‖ratioResponse (f t) v‖ ≤ 2359296 * ∑ e, ‖v e‖ := by
  have hn := exceptions_nonzero hm hd F hnear hfar (by linarith)
  have hp : PoleFree (f t) := by
    refine ⟨hn.1, ?_⟩
    rw [blockSquare_permanent]
    exact (div_ne_zero_iff.mp hn.2).1
  refine ⟨hp, ?_⟩
  have hs' : δ + 3 * F.card / (m : ℝ) ≤ 1 / 100 := by linarith
  obtain ⟨a, b, h, hr, he⟩ := scale_exceptions hm hd F hnear hfar hs'
  exact (h.slope hm hs (by norm_num : (0 : ℝ) ≤ 3) hp
    (lineBound_exceptions hm hd F hnear hfar)
    (fun e ↦ if hx : e ∈ F then he e hx else (hr e hx).trans (by linarith))
    hv).trans_eq (by ring)

theorem near_slope {f : ℝ → Cell m → ℂ} {v : Cell m → ℂ} {t : ℝ}
    (hm : 0 < m) (hd : 0 ≤ δ) (hs : δ ≤ 1/45056) (hn : ∀ e, ‖f t e - 1‖ ≤ δ)
    (hv : ∀ e, HasDerivAt (fun s ↦ f s e) (v e) t) :
    PoleFree (f t) ∧ ‖ratioResponse (f t) v‖ ≤ 8650752 * δ * ∑ e, ‖v e‖ := by
  have hp := (exceptional_slope hm hd ∅ (by simpa using hs)
    (fun e _ ↦ hn e) (by simp) hv).1
  have hb : LineBound (f t - 1) δ := by
    simpa using lineBound_exceptions hm hd ∅ (fun e _ ↦ hn e) (by simp)
  obtain ⟨a,b,h⟩ := scale_lines hm hd (by linarith) hb
  have he (e) : ‖rescale (f t) a b e - 1‖ ≤ 11*δ :=
    (h.deviation (by linarith) e).trans (by linarith [hn e])
  exact ⟨hp,(h.slope hm hs (by positivity) hp hb he hv).trans_eq (by ring)⟩

end
end
end Sudoku
