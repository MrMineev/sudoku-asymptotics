module

public import Sudoku.LineMeans
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Complex matrix scaling by contraction

For factors `1+x` and `1+y`, remove the linear terms `x+y` and
apply the line-mean right inverse to the rest. The contraction needs
only small average absolute errors on every line, not small entries.
-/

namespace Sudoku
@[expose] public section
open Finset Metric
noncomputable section
variable {m : ℕ} {δ : ℝ} {z : Cell m → ℂ}

namespace Scaling

def remainder (z : Cell m → ℂ) (p : Pair m) (e : Cell m) :=
  z e * (1 + p.1 e.1) * (1 + p.2 e.2) - 1 - p.1 e.1 - p.2 e.2

private theorem factor_bound (hs : δ ≤ 1 / 100) (w : ℂ) {x : ℂ} (hx : ‖x‖ ≤ 4 * δ) :
    ‖w * (1 + x) - 1‖ ≤ 2 * ‖w - 1‖ + 4 * δ := by
  have h : ‖1 + x‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one]
    linarith
  rw [show w * (1 + x) - 1 = (1 + x) * (w - 1) + x by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg _)) hx

private theorem entry_lip (hs : δ ≤ 1 / 100) {p r : Pair m}
    (hp : ‖p‖ ≤ 4 * δ) (hr : ‖r‖ ≤ 4 * δ) (e : Cell m) :
    ‖(remainder z p - remainder z r) e‖ ≤ (4 * ‖z e - 1‖ + 8 * δ) * ‖p - r‖ := by
  have hy := factor_bound hs (z e) ((norm_le_pi_norm p.2 e.2).trans ((norm_snd_le p).trans hp))
  have hx := factor_bound hs (z e) ((norm_le_pi_norm r.1 e.1).trans ((norm_fst_le r).trans hr))
  have hu : ‖p.1 e.1 - r.1 e.1‖ ≤ ‖p - r‖ :=
    (norm_le_pi_norm (p - r).1 e.1).trans (norm_fst_le _)
  have hv : ‖p.2 e.2 - r.2 e.2‖ ≤ ‖p - r‖ :=
    (norm_le_pi_norm (p - r).2 e.2).trans (norm_snd_le _)
  rw [show (remainder z p - remainder z r) e =
    (z e * (1 + p.2 e.2) - 1) * (p.1 e.1 - r.1 e.1) +
    (z e * (1 + r.1 e.1) - 1) * (p.2 e.2 - r.2 e.2) by
      simp only [Pi.sub_apply, remainder]; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hy hu (norm_nonneg _) ((norm_nonneg _).trans hy))
    (mul_le_mul hx hv (norm_nonneg _) ((norm_nonneg _).trans hx))).trans_eq (by ring)

private theorem remainder_lip (hs : δ ≤ 1 / 100) (hz : LineBound (z - 1) δ)
    {p r : Pair m} (hp : ‖p‖ ≤ 4 * δ) (hr : ‖r‖ ≤ 4 * δ) :
    LineBound (remainder z p - remainder z r) (12 * δ * ‖p - r‖) := by
  have h (f : Fin m → Cell m) (hf : ∑ i, ‖(z - 1) (f i)‖ ≤ (m : ℝ) * δ) :
      ∑ i, ‖(remainder z p - remainder z r) (f i)‖ ≤ (m : ℝ) * (12 * δ * ‖p - r‖) := by
    apply (sum_le_sum (s := univ) fun i _ ↦ entry_lip (z := z) hs hp hr (f i)).trans
    rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc _ _ ‖p - r‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [Pi.sub_apply, Pi.one_apply] at hf
    linarith
  exact ⟨fun i ↦ h (fun j ↦ (i,j)) (hz.rows i), fun j ↦ h (fun i ↦ (i,j)) (hz.cols j)⟩

def step (z : Cell m → ℂ) (p : Pair m) := correct (remainder z p)

theorem step_lip (hm : 0 < m) (hd : 0 ≤ δ) (hs : δ ≤ 1 / 100) (hz : LineBound (z - 1) δ)
    {p r : Pair m} (hp : ‖p‖ ≤ 4 * δ) (hr : ‖r‖ ≤ 4 * δ) :
    ‖step z p - step z r‖ ≤ 1 / 2 * ‖p - r‖ := by
  rw [step, step, ← correct_sub]
  apply (correct_bound hm (by positivity) (remainder_lip hs hz hp hr)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem exists_step_fixed (hm : 0 < m) (hd : 0 ≤ δ) (hs : δ ≤ 1 / 100)
    (hz : LineBound (z - 1) δ) :
    ∃ p : Pair m, ‖p‖ ≤ 4 * δ ∧ step z p = p := by
  let B := closedBall (0 : Pair m) (4 * δ)
  have hb (p : Pair m) : p ∈ B ↔ ‖p‖ ≤ 4 * δ := by
    rw [show B = closedBall _ _ from rfl, mem_closedBall, dist_zero_right]
  have h0 : ‖(0 : Pair m)‖ ≤ 4 * δ := by simpa using (show 0 ≤ 4 * δ by positivity)
  have hu : ‖step z 0‖ ≤ 2 * δ := by
    rw [step, show remainder z 0 = z - 1 by ext e; simp [remainder]]
    exact correct_bound hm hd hz
  have hmap : Set.MapsTo (step z) B B := by
    intro p hp
    rw [hb] at hp ⊢
    have h := step_lip hm hd hs hz hp h0
    rw [sub_zero] at h
    linarith [norm_le_norm_sub_add (step z p) (step z 0)]
  have hcon : ContractingWith ⟨1 / 2, by norm_num⟩ (hmap.restrict (step z) B B) := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro p r
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact step_lip hm hd hs hz ((hb _).mp p.property) ((hb _).mp r.property)
  obtain ⟨p, hp, he, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hcon ((hb _).mpr h0) (edist_ne_top _ _)
  exact ⟨p, (hb p).mp hp, he⟩

end Scaling

structure Scaled (z : Cell m → ℂ) (δ : ℝ) (a b : Fin m → ℂ) : Prop where
  left : ∀ i, ‖a i - 1‖ ≤ 4 * δ
  right : ∀ j, ‖b j - 1‖ ≤ 4 * δ
  rows : ∀ i, ∑ j, (rescale z a b (i,j) - 1) = 0
  cols : ∀ j, ∑ i, (rescale z a b (i,j) - 1) = 0

open Scaling in
theorem scale_lines_normalized (hm : 0 < m) (hd : 0 ≤ δ) (hs : δ ≤ 1 / 100)
    (hz : LineBound (z - 1) δ) : ∃ a b, Scaled z δ a b ∧ ∑ j, (b j - 1) = 0 := by
  obtain ⟨p, hp, he⟩ := exists_step_fixed hm hd hs hz
  have h := correct_sums hm (remainder z p)
  unfold step at he
  rw [he] at h
  have cancel (x y w : ℂ) : x - 1 - y - w + y + w = x - 1 := by ring
  simp only [remainder, cancel] at h
  refine ⟨fun i ↦ 1 + p.1 i, fun j ↦ 1 + p.2 j, ⟨?_, ?_, h.1, h.2⟩, ?_⟩
  · intro i
    rw [add_sub_cancel_left]
    exact (norm_le_pi_norm p.1 i).trans ((norm_fst_le p).trans hp)
  · intro j
    rw [add_sub_cancel_left]
    exact (norm_le_pi_norm p.2 j).trans ((norm_snd_le p).trans hp)
  · simp only [add_sub_cancel_left]
    rw [← he]
    simp only [correct, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, avg, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0),
      sub_self]

theorem scale_lines (hm : 0 < m) (hd : 0 ≤ δ) (hs : δ ≤ 1 / 100)
    (hz : LineBound (z - 1) δ) : ∃ a b, Scaled z δ a b := by
  obtain ⟨a, b, h, _⟩ := scale_lines_normalized hm hd hs hz
  exact ⟨a, b, h⟩

namespace Scaled
variable {a b : Fin m → ℂ}

private theorem factor_ne (hs : δ ≤ 1 / 100) {w : ℂ} (hw : ‖w - 1‖ ≤ 4 * δ) : w ≠ 0 := by
  rintro rfl
  simp only [zero_sub, norm_neg, norm_one] at hw
  linarith

theorem nonzero (h : Scaled z δ a b) (hs : δ ≤ 1 / 100) :
    (∀ i, a i ≠ 0) ∧ (∀ j, b j ≠ 0) :=
  ⟨fun i ↦ factor_ne hs (h.left i), fun j ↦ factor_ne hs (h.right j)⟩

theorem deviation (h : Scaled z δ a b) (hs : δ ≤ 1 / 100) (e : Cell m) :
    ‖rescale z a b e - 1‖ ≤ 2 * ‖z e - 1‖ + 9 * δ := by
  have ha := h.left e.1
  have hb := h.right e.2
  have hd : 0 ≤ δ := by linarith [norm_nonneg (a e.1 - 1)]
  have hb' : ‖b e.2‖ ≤ 5 / 4 := by
    have ht := norm_le_norm_sub_add (b e.2) 1
    rw [norm_one] at ht
    linarith
  have hp : ‖a e.1 * b e.2 - 1‖ ≤ 9 * δ := by
    rw [show a e.1 * b e.2 - 1 = (a e.1 - 1) * b e.2 + (b e.2 - 1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul ha hb' (norm_nonneg _) (by positivity)]
  have hp' : ‖a e.1 * b e.2‖ ≤ 2 := by
    have ht := norm_le_norm_sub_add (a e.1 * b e.2) 1
    rw [norm_one] at ht
    linarith
  rw [show rescale z a b e - 1 =
    a e.1 * b e.2 * (z e - 1) + (a e.1 * b e.2 - 1) by unfold rescale; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hp' (norm_nonneg _)) hp

end Scaled

theorem lineBound_exceptions (hm : 0 < m) (hd : 0 ≤ δ) (F : Finset (Cell m))
    (hnear : ∀ e ∉ F, ‖z e - 1‖ ≤ δ) (hfar : ∀ e ∈ F, ‖z e‖ ≤ 11 / 10) :
    LineBound (z - 1) (δ + 3 * F.card / (m : ℝ)) := by
  let η := δ + 3 * F.card / (m : ℝ)
  have hline (f : Fin m → Cell m) (hf : Function.Injective f) :
      ∑ i, ‖(z - 1) (f i)‖ ≤ (m : ℝ) * η := by
    have hc : (univ.filter fun i ↦ f i ∈ F).card ≤ F.card :=
      card_le_card_of_injOn f (fun _ h ↦ (mem_filter.mp h).2) hf.injOn
    have hu (i) : ‖(z - 1) (f i)‖ ≤ δ + if f i ∈ F then 3 else 0 := by
      simp only [Pi.sub_apply, Pi.one_apply]
      split
      · next h =>
          apply (norm_sub_le _ _).trans
          rw [norm_one]
          linarith [hfar _ h]
      · next h => simpa using hnear _ h
    apply (sum_le_sum (s := univ) fun i _ ↦ hu i).trans
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, card_univ, Fintype.card_fin]
    unfold η
    rw [mul_add, mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
    linarith [Nat.cast_le (α := ℝ) |>.mpr hc]
  constructor
  · exact fun i ↦ hline (fun j ↦ (i,j)) (fun _ _ h ↦ congrArg Prod.snd h)
  · exact fun j ↦ hline (fun i ↦ (i,j)) (fun _ _ h ↦ congrArg Prod.fst h)

theorem scale_exceptions (hm : 0 < m) (hd : 0 ≤ δ) (F : Finset (Cell m))
    (hnear : ∀ e ∉ F, ‖z e - 1‖ ≤ δ) (hfar : ∀ e ∈ F, ‖z e‖ ≤ 11 / 10)
    (hs : δ + 3 * F.card / (m : ℝ) ≤ 1 / 100) :
    ∃ a b, Scaled z (δ + 3 * F.card / (m : ℝ)) a b ∧
      (∀ e ∉ F, ‖rescale z a b e - 1‖ ≤ 11 * (δ + 3 * F.card / (m : ℝ))) ∧
      ∀ e ∈ F, ‖rescale z a b e - 1‖ ≤ 3 := by
  let η := δ + 3 * F.card / (m : ℝ)
  have hη : δ ≤ η := le_add_of_nonneg_right (by positivity)
  have hz := lineBound_exceptions hm hd F hnear hfar
  obtain ⟨a, b, h⟩ := scale_lines hm (hd.trans hη) hs hz
  refine ⟨a, b, h, fun e he ↦ (h.deviation hs e).trans ?_, ?_⟩
  · linarith [(hnear e he).trans hη]
  intro e he
  have hu (w : ℂ) (hw : ‖w - 1‖ ≤ 4 * η) : ‖w‖ ≤ 5 / 4 := by
    have ht := norm_le_norm_sub_add w 1
    rw [norm_one] at ht
    change η ≤ 1 / 100 at hs
    linarith
  apply (norm_sub_le _ _).trans
  rw [rescale, norm_mul, norm_mul, norm_one]
  have ht := mul_le_mul (hfar e he) (hu _ (h.left e.1)) (norm_nonneg _) (by norm_num)
  linarith [mul_le_mul ht (hu _ (h.right e.2)) (norm_nonneg _) (by norm_num)]
end
end
end Sudoku
