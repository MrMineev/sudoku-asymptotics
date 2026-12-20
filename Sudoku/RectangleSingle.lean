module

public import Sudoku.RectangleSpike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform one-word estimate on the sparse comparison discs -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Mesh Real
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {s : Symbol m} {z : Array m k}

def common (z : Array m k) : Centre m k := fun i j ↦ z (some i,j) / m

theorem impulse_error (hm : 2 ≤ m) (b : Fin k ↪ Allowed f s)
    {L : ℝ} (hL : 0 ≤ L) (hl : L ≤ 7) (hc : Centred z L)
    (i : Fin k) (j : Fin m) :
    ‖Sudoku.response (permMatrix (z ∘ view b))
      (permMatrix (impulse (some i,j) (z (some i,j)) ∘ view b)) -
      common z i j‖ ≤ 120000000 / (m:ℝ)^2 * penalty f s j := by
  let n := Rect.size f s
  let x := z (some i,j)
  let u := if permits f s j then x else 0
  let V := permMatrix (impulse (some i,j) x ∘ view b)
  let r := Sudoku.response (permMatrix (z ∘ view b)) V
  have hn : m ≤ 2 * n := size_lower hm f s
  have hn' : 0 < n := by omega
  have hp : 0 < m := by omega
  have he : (m:ℝ) ≤ 2 * n := by exact_mod_cast hn
  have hd : (m:ℝ)*(196608*L+196736*L) ≤ 1000000*L*n := by
    linarith only [mul_le_mul_of_nonneg_right he hL, show 0 ≤ L*n by positivity]
  have hx : ‖x‖ ≤ 8 := by
    have ht := norm_le_norm_sub_add x 1
    rw [norm_one] at ht
    exact ht.trans (by linarith [show ‖x-1‖ ≤ L from hc.near _])
  have hu : ‖u‖ ≤ 8 := by unfold u; split; exact hx; simp
  have hv : ∑ t, ∑ a, V a t = u := by
    simpa only [Fintype.sum_prod_type,V,permMatrix,Matrix.of_apply,Function.comp_apply,
      impulse,u] using impulse_sum b i j x
  have hw : ∑ t, ∑ a, ‖V a t‖ = ‖u‖ := by
    simp only [V,permMatrix,Matrix.of_apply,Function.comp_apply,impulse,u,apply_ite norm,norm_zero]
    simpa only [Fintype.sum_prod_type] using impulse_sum b i j ‖x‖
  have ht := scaled_response (hc.view_mild hm hL b) hn' hd V
  rw [hv,hw] at ht
  have h₁ : (m:ℝ)^2 * ‖r - u/n‖ ≤ 112000000 := by
    rw [sq,mul_assoc]
    apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans
    change (m:ℝ) * (1000000 * L * (‖u‖ / n)) ≤ _
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply (mul_le_mul he (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) hu
      (norm_nonneg _) (by norm_num)) (by positivity) (by positivity)).trans
    linarith
  have h₂ : (m:ℝ)^2 * ‖u/n - x/m‖ ≤ 16 * penalty f s j := by
    by_cases hj : permits f s j
    · have hnm : n ≤ m ∧ m ≤ n+1 := by unfold n Rect.size; rw [allowed_card]; split <;> omega
      have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm.1
      have hmn : (m:ℝ) ≤ n+1 := by exact_mod_cast hnm.2
      have hn₀ : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn'.ne'
      have hm₀ : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [show u = x from ite_eq_left hj,penalty,ite_eq_left hj,
        show x/(n:ℂ) - x/m = x*((m:ℂ)-n)/(n*m) by field_simp,
        norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
        ← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hnm')]
      field_simp
      nlinarith [mul_le_mul hx (show (m:ℝ)-n ≤ 1 by linarith) (by linarith) (by norm_num)]
    rw [show u = 0 from ite_eq_right hj,penalty,ite_eq_right hj,zero_div,zero_sub,norm_neg,norm_div,
      Complex.norm_natCast,show (m:ℝ)^2 * (‖x‖ / m) = m * ‖x‖ by field_simp]
    nlinarith
  change ‖r - x/m‖ ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub r (u/n) (x/m))
    (sq_nonneg (m:ℝ))).trans
  have hb : 1 ≤ penalty f s j := by unfold penalty; split <;> simp
  linarith

theorem centred_single (hm : 2 ≤ m) (hk : k < m) {L : ℝ} (hL : 0 ≤ L) (hl : L ≤ 7)
    (hc : Centred z L) (f : Placement m h) :
    SingleBound f z (common z) 120000000 := by
  intro σ p y s i hi
  obtain ⟨a,_⟩ := generating_permanents hk (permuted f σ) z
  by_cases hn : factor (permuted f σ) s z = 0
  · rw [markRatio,hn,div_zero,norm_zero]
    exact mul_nonneg (by positivity) (penalty_nonneg ..)
  rw [single_response (a s) _ _ _ _ _ hi hn]
  exact impulse_error hm (a s) hL hl hc _ _

theorem scaled_disc_norm (hg : 10^16 ≤ growth m) (hk : k < m)
    (hz : Disc (64*radius m) (cutoff m) z) :
    ∃ a, (∀ l, a l ≠ 0) ∧ (∀ l, ‖a l‖ ≤ 5/4) ∧
      ∃ L, 0 ≤ L ∧ L ≤ 7 ∧ Centred (gauge a z) L := by
  let δ := 64*radius m + 6*cutoff m/(m:ℝ)
  have hp : 0 < growth m := by linarith
  have hr : 0 ≤ 64 * radius m := by unfold radius; positivity
  have hd : 0 ≤ δ := add_nonneg hr (by positivity)
  have hs : δ ≤ 1/100000 := by
    have ht : 1 ≤ growth m := by linarith
    have hn : (cutoff m:ℝ) ≤ 2 * growth m ^ 19 := by
      rw [cutoff,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (by positivity : 0 ≤ growth m ^ 19),one_le_pow₀ ht (n := 19)]
    have hu : (cutoff m:ℝ) / m ≤ 2 / growth m := by
      rw [← growth_pow m]
      field_simp
      linarith
    have hb : radius m ≤ 1 / growth m :=
      one_div_le_one_div_of_le hp (le_self_pow₀ ht (by decide : 9 ≠ 0))
    unfold δ
    rw [mul_div_assoc]
    have hb' : 2 / growth m ≤ 1 / 10^10 := by field_simp; linarith
    linarith [show 1/growth m ≤ 2/growth m by gcongr; norm_num]
  have he (e) : ‖z e - 1‖ ≤ 3 := by
    obtain ⟨F,_,h₁,h₂⟩ := hz
    by_cases h : e ∈ F
    · exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [h₂ e h])
    unfold δ at hs
    linarith [h₁ e h,show 0 ≤ 6*cutoff m/(m:ℝ) by positivity]
  let b := Fin.castLEEmb hk.le
  obtain ⟨a,ha,hu,hc⟩ := scale_array hk hd hs b (hz.unfold_bound hr hk b) he
  exact ⟨a,ha,hu,_,by positivity,by linarith,hc⟩

theorem scaled_disc (hg : 10^16 ≤ growth m) (hk : k < m)
    (hz : Disc (64*radius m) (cutoff m) z) :
    ∃ a, (∀ l, a l ≠ 0) ∧ ∃ L, 0 ≤ L ∧ L ≤ 7 ∧ Centred (gauge a z) L := by
  obtain ⟨a,ha,_,hc⟩ := scaled_disc_norm hg hk hz
  exact ⟨a,ha,hc⟩

theorem disc_single (hm : 2 ≤ m) (hg : 10^16 ≤ growth m) (hk : k < m)
    (hz : Disc (64*radius m) (cutoff m) z) (f : Placement m h) :
    ∃ c, SingleBound f z c 120000000 := by
  obtain ⟨a,ha,L,hL,hl,hc⟩ := scaled_disc hg hk hz
  refine ⟨common (gauge a z),?_⟩
  intro σ p y s i hi
  obtain ⟨b,_⟩ := generating_permanents hk (permuted f σ) z
  rw [← mark_gauge (b s) a ha]
  exact centred_single hm hk hL hl hc f σ p y s i hi

def leafConstant := 52 * √(exp (leafBase 120000000)) + 1

theorem leaf_low : ∀ᶠ m : ℕ in Filter.atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ (f : Placement m h) (i : Fin k),
    ∑ p ∈ smallMarks (leafMasks m i), Network.rms (read f p)^2 ≤ (leafConstant / m)^2 := by
  filter_upwards [growth_large,low_transfer,Filter.eventually_ge_atTop 2]
    with m hg ht hm k h hh hp hk f i
  have hm' : 0 < m := by omega
  have hd : DiscBound (leafMasks m i) f (2 * √(exp (leafBase 120000000)) / m) := by
    intro z hz
    obtain ⟨c,hc⟩ := disc_single hm hg.1 (by omega : k < m) hz f
    exact ⟨c,hc.sum hm' (by norm_num) i⟩
  apply (ht k h hh hp hk f _ (closed_leaf i) _ (by positivity) hd).trans
  apply pow_le_pow_left₀ (by positivity) _ 2
  have he : exp (-(m:ℝ)) ≤ 1 / m := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (m:ℝ)])
  unfold leafConstant
  rw [add_div,← mul_div_assoc,← mul_assoc]
  exact add_le_add (by norm_num) he

end
end
end Sudoku.Rect.Stack
