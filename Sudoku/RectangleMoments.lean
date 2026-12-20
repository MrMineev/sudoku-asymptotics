module

public import Sudoku.RectangleBlend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eliminating the mesh from partial-stack jets

The coordinate moments depend on their individual target counts.
The first moment still vanishes, so degree six uses at most three sites.
-/

namespace Sudoku.Rect
@[expose] public section
open Mesh AnalyticWeights Finset Filter Topology
open scoped Classical
noncomputable section
variable {m k h n μ q : ℕ} {ζ : ℂ}

def exactMoment (μ : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | n+2 => -((n:ℂ)+1) * (exactMoment μ (n+1) + exactMoment μ n) / μ

theorem exact_moment (hμ : 0 < μ) (hz : IsPrimitiveRoot ζ q) (hq : μ^2 + n < q) :
    Mesh.moment ζ q μ n = exactMoment μ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact moment_zero hμ hz (by omega)
    | 1 => exact moment_one hμ hz hq
    | n+2 =>
      rw [exactMoment,eq_div_iff (Nat.cast_ne_zero.mpr hμ.ne'),mul_comm, moment_step hμ hz (by omega),
        ih (n+1) (by omega) (by omega),ih n (by omega) (by omega)]

def siteMoment (h : ℕ) (t : Fin n → Index m k) :=
  ∏ e, exactMoment (target m k h e) (multiplicityAt t e)

theorem tuple_exact (hm : 3 ≤ m) (hh : h < m) (hk : k+1 < m)
    (hz : IsPrimitiveRoot ζ (m^6)) (hn : n ≤ 6) (t : Fin n → Index m k) :
    ∑ v : Index m k → Fin (m^6), (∏ e, fullProduct ζ h e (v e)) *
      (∏ i, rayOffset ζ v (t i)) = siteMoment h t := by
  have hd (e : Index m k) : exactMoment (target m k h e) (multiplicityAt t e) =
      ∑ i : Fin (m^6), fullProduct ζ h e i * (meshPoint ζ i - 1)^multiplicityAt t e := by
    obtain ⟨h₁,h₂⟩ := mean_bounds hh hk e
    have ht : multiplicityAt t e ≤ n := by
      unfold multiplicityAt
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hu : target m k h e ^ 2 + multiplicityAt t e < m^6 := by
      have hv := Nat.pow_le_pow_left h₂ 2
      rw [← pow_mul] at hv
      have hw : 9 ≤ m^2 := by nlinarith
      have hx : 1 ≤ m^4 := Nat.one_le_pow _ _ (by omega)
      nlinarith [Nat.mul_le_mul_right (m^4) hw]
    rw [← exact_moment (by omega) hz hu,Mesh.moment,cellAverage,sum_div]
    apply sum_congr rfl
    intro i _
    unfold fullProduct Mesh.cellWeight meshPoint
    ring
  unfold siteMoment
  simp_rw [hd]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro v _
  rw [prod_mul_distrib]
  congr 1
  rw [← prod_fiberwise univ t (fun i ↦ rayOffset ζ v (t i))]
  apply prod_congr rfl
  intro e _
  rw [multiplicityAt,← prod_const]
  exact prod_congr rfl fun i hi ↦ congrArg (rayOffset ζ v) (mem_filter.mp hi).2

def repeatedJet (k : ℕ) (f : Placement m h) (n : ℕ) :=
  ∑ t : Fin n → Index m k with repeated t, siteMoment h t * mixedJet (shifted f) t

theorem repeatedJet_one (k : ℕ) (f : Placement m h) : repeatedJet k f 1 = 0 := by
  apply sum_eq_zero
  intro t ht
  have hs := support_le t (mem_filter.mp ht).2
  have hp := card_pos.mpr (show (univ.image t).Nonempty from
    ⟨t 0,mem_image_of_mem _ (mem_univ 0)⟩)
  omega

theorem repeatedJet_three (hn : n ≤ 6) (k : ℕ) (f : Placement m h) :
    repeatedJet k f n = ∑ t : Fin n → Index m k with repeated t ∧ (univ.image t).card ≤ 3,
      siteMoment h t * mixedJet (shifted f) t := by
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext t
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun ht ↦ ⟨ht,by have := support_le t ht; omega⟩,And.left⟩

theorem fullJet_eq (hm : 3 ≤ m) (hh : h < m) (hk : k+1 < m)
    (hz : IsPrimitiveRoot ζ (m^6)) (hn : n ≤ 6) (f : Placement m h) :
    fullJet k f ζ n = repeatedJet k f n := by
  have ha := shifted_analytic (by omega) hh (by omega : k < m) f
  have hd (v : Index m k → Fin (m^6)) := ray_smooth ha (rayOffset ζ v) n
  unfold fullJet jet rayMean productMean
  rw [iteratedDeriv_fun_sum (fun v _ ↦ contDiffAt_const.mul (hd v))]
  simp_rw [iteratedDeriv_const_mul _ (hd _),coordinate_expansion ha,mul_sum]
  rw [sum_comm]
  trans ∑ t : Fin n → Index m k, siteMoment h t * mixedJet (shifted f) t
  · apply sum_congr rfl
    intro t _
    rw [← tuple_exact hm hh hk hz hn t,sum_mul]
    exact sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  symm
  apply sum_subset (filter_subset _ _)
  intro t ht hu
  have hr : ¬repeated t := fun h ↦ hu (mem_filter.mpr ⟨ht,h⟩)
  obtain ⟨e,he⟩ := not_forall.mp hr
  have hz' : siteMoment h t = 0 :=
    prod_eq_zero (mem_univ e) (by rw [not_ne_iff.mp he,exactMoment])
  rw [hz',zero_mul]

theorem jetSix_congr {u v : ℕ → ℂ} (h : ∀ n ≤ 6, u n = v n) : jetSix u = jetSix v := by
  have he (n : ℕ) (hn : n ≤ 6) : logJet u n = logJet v n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [logJet]
      | succ n =>
        rw [logJet,logJet,h _ hn]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [h (i.val+1) (by omega),ih (n-i.val) (by omega) (by omega)]
  apply sum_congr rfl
  intro i hi
  rw [he i (by have := mem_range.mp hi; omega)]

theorem repeated_gap (hz : IsPrimitiveRoot ζ (m^6)) (hm : 10^26 ≤ m)
    (hg : 10^16 ≤ growth m) (hl : Real.log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) (f : Placement m h) :
    ‖logSix (peak k f ζ) - logPolynomial (repeatedJet k f)‖ ≤ 14/(m:ℝ)^2 := by
  rw [← jetSix_polynomial (repeatedJet_one k f)]
  rw [← jetSix_congr (fun _ hn ↦ fullJet_eq (by omega) hh hk hz hn f)]
  exact jet_gap hz hm hg hl hh hk f

def RepeatedEstimate : Prop :=
  ∃ r : ℕ → ℝ, Tendsto (fun m : ℕ ↦ (m:ℝ)*r m) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∀ k h : ℕ, h < m → 0 < k → k+1 < m →
      ∃ f : Placement m h, ‖logPolynomial (repeatedJet k f) - correction m k h‖ ≤ r m

theorem six_of_repeated (h : RepeatedEstimate) : SixEstimate := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨fun m ↦ 14/(m:ℝ)^2 + r m,?_,?_⟩
  · have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul 14).add hr
    rw [mul_zero,zero_add] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Pi.inv_apply]
    field_simp
  filter_upwards [growth_large,eventually_ge_atTop (10^26),he] with m hg hm he k h hh hk hu
  obtain ⟨f,hf⟩ := he k h hh hk hu
  have hp : 0 < m := by omega
  have hz := Complex.isPrimitiveRoot_exp (m^6) (by positivity)
  exact ⟨f,_,hz,(norm_sub_le_norm_sub_add_norm_sub _ (logPolynomial (repeatedJet k f)) _).trans
    (add_le_add (repeated_gap hz hm hg.1 hg.2 hh hu f) hf)⟩

theorem statement_of_repeated (hc : RepeatedEstimate) (hd : DependenceEstimate) : Statement :=
  statement_of_six (six_of_repeated hc) hd

end
end
end Sudoku.Rect
