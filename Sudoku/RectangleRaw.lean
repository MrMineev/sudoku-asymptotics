module

public import Sudoku.RectangleTilt
public import Sudoku.RectangleCentral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing large weighted exceptional sets in the original coordinates -/

namespace Sudoku.Rect
@[expose] public section
open Finset Real Filter Mesh
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ} {z : Array m k}

def exceptions (z : Array m k) :=
  univ.filter fun e ↦ radius m ≤ ‖z e - 1‖

def raw (m k : ℕ) : Set (Array m k) := {z | cost (exceptions z) < cutoff m}

theorem raw_subset (hu : ∀ e, ‖z e‖ = 1) (hz : z ∈ raw m k) : z ∈ region m k := by
  refine ⟨1,fun _ ↦ one_ne_zero,?_⟩
  rw [show gauge 1 z = z by funext e; simp [gauge_apply]]
  exact ⟨hu,exceptions z,Nat.le_of_lt hz,fun e he ↦ le_of_not_ge
    (fun h ↦ he (mem_filter.mpr ⟨mem_univ _,h⟩)),fun e _ ↦ by rw [hu]; norm_num⟩

def discarded (f : Placement m h) (z : Array m k) :=
  ((region m k).indicator (ratio f) z - (raw m k).indicator (ratio f) z) *
    ∏ e, poissonWeight (target m k h e) (z e)

def rawWeight (h : ℕ) (e : Index m k) :=
  charged m (target m k h e) (copies m e.1) (radius m)

theorem rawWeight_nonneg (h : ℕ) (e : Index m k) (x : ℂ) : 0 ≤ rawWeight h e x :=
  mul_nonneg (exp_pos _).le (norm_nonneg _)

theorem discarded_bound (hm : 2 ≤ m) (hg : 10^16 ≤ growth m) (hh : h < m) (hk : k < m)
    (hu : ∀ e, ‖z e‖ = 1) (f : Placement m h) :
    ‖discarded f z‖ ≤ exp (84000000*m - cutoff m * tilt m (radius m)) *
      ∏ e, rawWeight h e (z e) := by
  have hn := mul_nonneg (exp_pos (84000000*m - cutoff m * tilt m (radius m))).le
    (prod_nonneg (s := univ) fun e _ ↦ rawWeight_nonneg h e (z e))
  unfold discarded
  by_cases hr : z ∈ raw m k
  · simpa only [Set.indicator_of_mem (raw_subset hu hr),Set.indicator_of_mem hr,
      sub_self,zero_mul,norm_zero] using hn
  rw [Set.indicator_of_notMem hr,sub_zero]
  by_cases hz : z ∈ region m k
  · rw [Set.indicator_of_mem hz,norm_mul,norm_prod]
    have ht : cutoff m * tilt m (radius m) ≤
        ∑ e, penalty m (copies m e.1) (radius m) (z e) := by
      unfold penalty
      rw [← sum_filter,← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold tilt; positivity)
      have he : cutoff m ≤ cost (exceptions z) := le_of_not_gt hr
      simpa only [cost,exceptions,Nat.cast_sum] using Nat.cast_le (α := ℝ) |>.mpr he
    unfold rawWeight charged
    rw [prod_mul_distrib,← exp_sum,← mul_assoc,← exp_add,sum_add_distrib,← mul_sum]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ ↦ norm_nonneg _)
    apply (ratio_charge hm hg hh hk hu hz f).trans
    rw [exp_le_exp]
    unfold squareCost
    linarith only [ht]
  · rw [Set.indicator_of_notMem hz,zero_mul,norm_zero]
    exact hn

theorem rawWeight_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 100000000000 ≤ m)
    (hh : h < m) (hk : k+1 < m) (hq : 4*m^2 < q) (ht : log m + 1 ≤ tilt m (radius m)) :
    (∑ w : Index m k → Fin q, ∏ e, rawWeight h e (phase ζ w e)) ≤
      (q * exp (23000000002/m)) ^ Fintype.card (Index m k) := by
  rw [show (∑ w : Index m k → Fin q, ∏ e, rawWeight h e (phase ζ w e)) =
      ∏ e : Index m k, ∑ i : Fin q, rawWeight h e (ζ ^ i.val) from
    (Fintype.prod_sum (fun e : Index m k ↦ fun i : Fin q ↦ rawWeight h e (ζ ^ i.val))).symm]
  refine (prod_le_prod₀ (fun e _ ↦ sum_nonneg fun i _ ↦ rawWeight_nonneg h e (ζ ^ i.val))
    (fun e _ ↦ charged_sum hz hm (mean_bounds hh hk e).1 (copies_bound hh hk e).2
      (copies_bound hh hk e).1 ((Nat.mul_le_mul_left 4 (mean_bounds hh hk e).2).trans_lt hq)
      (by unfold radius growth; positivity) ht)).trans_eq ?_
  rw [prod_const,card_univ]

theorem absolute_discarded [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 100000000000 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) (hq : 4*m^2 < q) (f : Placement m h) :
    (∑ w : Index m k → Fin q, ‖discarded f (phase ζ w)‖) /
      (q:ℝ)^Fintype.card (Index m k) ≤ exp (-(m:ℝ)*growth m/256) := by
  have hp : 0 < m := by omega
  have hq' := NeZero.pos q
  have ht : log m + 1 ≤ tilt m (radius m) := by rw [cutoff_tilt hp]; nlinarith
  rw [div_le_iff₀ (by positivity)]
  apply (sum_le_sum fun w _ ↦ discarded_bound (by omega) hg hh (by omega)
    (fun e ↦ by simp [phase,hz.norm'_eq_one (NeZero.ne q)] :
      ∀ e, ‖phase ζ (w : Index m k → Fin q) e‖ = 1) f).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (rawWeight_sum hz hm hh hk hq ht) (exp_pos _).le).trans
  rw [mul_pow,mul_comm ((q:ℝ)^_),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have hc : (Fintype.card (Index m k):ℝ) ≤ (m:ℝ)^2 := by
    exact_mod_cast (show Fintype.card (Index m k) ≤ m^2 by
      simp only [Index,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,sq]
      exact Nat.mul_le_mul_right _ hk.le)
  have hb := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (23000000002:ℝ)/m)
  rw [show (m:ℝ)^2 * (23000000002/m) = 23000000002*m by field_simp] at hb
  have hn := log_nonneg (show (1:ℝ) ≤ ((m^4:ℕ):ℝ) by exact_mod_cast Nat.one_le_pow 4 m hp)
  linarith only [hb,cutoff_gain hp hg hl,mul_nonneg hn (Nat.cast_nonneg (α := ℝ) m),
    Nat.cast_nonneg (α := ℝ) m]

def rawCentral (k : ℕ) (f : Placement m h) (ζ : ℂ) :=
  poisson ζ (m^6) h ((raw m k).indicator (ratio f)) / exp (correction m k h)

theorem raw_error : ∀ᶠ m : ℕ in atTop, ∀ k h : ℕ, h < m → k+1 < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^6) → ∀ f : Placement m h,
      ‖central k f ζ - rawCentral k f ζ‖ ≤ exp (-(m:ℝ)) := by
  filter_upwards [growth_large,eventually_ge_atTop 100000000000] with m hg hm k h hh hk ζ hz f
  have hp : 0 < m := by omega
  let _ : NeZero m := ⟨hp.ne'⟩
  have hq : 4*m^2 < m^6 := by
    rw [show m^6 = m^4*m^2 by ring]
    exact Nat.mul_lt_mul_of_pos_right ((show 4 < m by omega).trans_le
      (Nat.le_self_pow (by decide : 4 ≠ 0) _)) (by positivity)
  rw [central,rawCentral,← sub_div,poisson,poisson,mass,mass,← sub_div,← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [norm_div,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),div_le_iff₀ (exp_pos _),← exp_add]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  apply (absolute_discarded hz hm hg.1 hg.2 hh hk hq f).trans
  rw [exp_le_exp]
  linarith [correction_lower hh hk,mul_le_mul_of_nonneg_left hg.1 (Nat.cast_nonneg (α := ℝ) m)]

end
end
end Sudoku.Rect
