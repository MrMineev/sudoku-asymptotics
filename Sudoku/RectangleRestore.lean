module

public import Sudoku.RectangleSite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restoring the full mesh weights in the raw central region -/

namespace Sudoku.Rect
@[expose] public section
open Finset Mesh AnalyticWeights Real
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ}

theorem near_support (hk : k < m) (h : ℕ) {t : Index m k → Fin q}
    (ht : (∏ e, nearProduct ζ h e (t e)) ≠ 0) (e : Index m k) :
    ‖phase ζ t e-1‖ < radius m := by
  apply lt_of_not_ge
  intro he
  have hu : siteRadius e ≤ ‖meshPoint ζ (t e)-1‖ := (site_bounds hk e).2.1.trans he
  apply ht
  apply prod_eq_zero (mem_univ e)
  simp [site_trim,trimLaw,trimWeight,hu]

theorem raw_patch (hk : k < m) (h : ℕ) (S : Finset (Index m k)) (w : Array m k)
    (G : Array m k → ℂ) :
    productMean (nearProduct (q := q) ζ h)
      (fun t ↦ (raw m k).indicator G (patch S w (phase ζ t))) =
    if cost (big S w) < cutoff m then
      productMean (nearProduct (q := q) ζ h) (fun t ↦ G (patch S w (phase ζ t)))
    else 0 := by
  have he (t : Index m k → Fin q) (ht : (∏ e, nearProduct ζ h e (t e)) ≠ 0) :
      exceptions (patch S w (phase ζ t)) = big S w := by
    ext e
    unfold exceptions big
    rw [mem_filter,mem_filter]
    by_cases hi : e ∈ S
    · simp [patch,hi]
    simp [patch,hi,not_le.mpr (near_support hk h ht e)]
  split
  · next hs =>
    apply sum_congr rfl
    intro t _
    by_cases ht : (∏ e, nearProduct ζ h e (t e)) = 0
    · rw [ht,zero_mul,zero_mul]
    have hr : patch S w (phase ζ t) ∈ raw m k := by
      change cost (exceptions _) < _
      rwa [he t ht]
    simp only [Set.indicator_of_mem hr]
  next hs =>
    apply sum_eq_zero
    intro t _
    by_cases ht : (∏ e, nearProduct ζ h e (t e)) = 0
    · rw [ht,zero_mul]
    have hr : patch S w (phase ζ t) ∉ raw m k := by
      change ¬ cost (exceptions _) < _
      rwa [he t ht]
    simp only [Set.indicator_of_notMem hr,mul_zero]

theorem restore_product (hz : IsPrimitiveRoot ζ (m^6)) (hm : 10^26 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) (f : Placement m h) :
    ‖poisson ζ (m^6) h ((raw m k).indicator (ratio f)) - peak k f ζ 1‖ ≤
      ‖peak k f ζ 1‖ * ((1+perturbCost m)^Fintype.card (Index m k) - 1) := by
  have hp : 0 < m := by omega
  obtain ⟨ho,hd⟩ := peak_laws hz (by omega) hg hl hh hk
  let P := nearProduct (k := k) (m := m) (q := m^6) ζ h
  let D := fullProduct (k := k) (m := m) (q := m^6) ζ h - P
  let B := fun (e : Index m k) (i : Fin (m^6)) ↦ insertion e (meshPoint ζ i)
  let F := fun t : Index m k → Fin (m^6) ↦ (raw m k).indicator (ratio f) (phase ζ t)
  have hP (e) : ∑ i, P e i = 1 := by
    rcases e with ⟨_|i,j⟩
    · exact hd.mass
    exact ho.mass
  have hn : productMean P F = peak k f ζ 1 := by
    rw [← near_product]
    apply sum_congr rfl
    intro t _
    by_cases ht : (∏ e, P e (t e)) = 0
    · change (∏ e, P e (t e)) * _ = (∏ e, P e (t e)) * _
      rw [ht,zero_mul,zero_mul]
    have hr : phase ζ t ∈ raw m k := by
      have he : exceptions (phase ζ t) = ∅ := by
        ext e; simp [exceptions,not_le.mpr (near_support (by omega) h ht e)]
      change cost (exceptions _) < _
      rw [he]
      simp [cost,cutoff]
    simp only [F,Set.indicator_of_mem hr,P]
  have hf : productMean (P+D) F = poisson ζ (m^6) h ((raw m k).indicator (ratio f)) := by
    rw [show P+D = fullProduct ζ h from add_sub_cancel _ _]
    exact full_product _ _ _ _
  rw [← hf,← hn]
  apply productMean_error (⟨0,by positivity⟩ : Fin (m^6)) hP (B := B) (norm_nonneg _)
    (fun _ _ ↦ (exp_pos _).le) (site_discrepancy hz hm hg hl hh hk)
  intro S v
  have he (t : Index m k → Fin (m^6)) : phase ζ (patch S v t) =
      patch S (phase ζ v) (phase ζ t) := by
    ext e; simp only [phase,patch]; split <;> rfl
  rw [hn]
  simp only [F,P,he,raw_patch (by omega : k < m)]
  split
  · next hs =>
    rw [near_nested (G := fun z ↦ ratio f (patch S (phase ζ v) z))]
    have hw (e) : ‖phase ζ v e‖ = 1 := by simp [phase,hz.norm'_eq_one (by positivity)]
    exact frozen_bound (by omega) hh (by omega) hg hw hs f ho hd
  rw [norm_zero]
  exact mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ ↦ (exp_pos _).le)

theorem perturb_small (hm : 2 ≤ m) (hg : 10^16 ≤ growth m)
    (hl : log m ≤ growth m / 1000000) (hk : k < m) :
    (1+perturbCost m)^Fintype.card (Index m k) - 1 ≤ 2/(m:ℝ)^2 := by
  have hp : 0 < m := by omega
  have hn : 0 ≤ perturbCost m := by unfold perturbCost; positivity
  have hc : (Fintype.card (Index m k):ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show Fintype.card (Index m k) ≤ m^2 by
      simp only [Index,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,sq]
      exact Nat.mul_le_mul_right _ hk)
  have ht : (m:ℝ)^2 * perturbCost m ≤ 1/(m:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),perturbCost,← exp_zero,
      show (m:ℝ)^2 = exp (2*log m) by rw [two_mul,exp_add,exp_log (by positivity),sq],
      show (5:ℝ) = exp (log 5) by rw [exp_log (by norm_num)],
      ← exp_add,← exp_add,← exp_add,exp_le_exp]
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have hs : 1/(m:ℝ)^2 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by nlinarith [show (2:ℝ) ≤ m by exact_mod_cast hm])
  have hu : 1 + perturbCost m ≤ exp (perturbCost m) := by
    rw [add_comm]; exact add_one_le_exp _
  rw [sub_le_iff_le_add]
  apply (pow_le_pow_left₀ (by positivity) hu _).trans
  rw [← exp_nat_mul]
  apply (exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hc hn).trans ht)).trans
  apply (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith [show 2/(m:ℝ)^2 = 2*(1/(m:ℝ)^2) by ring,
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/(m:ℝ)^2)]

end
end
end Sudoku.Rect
