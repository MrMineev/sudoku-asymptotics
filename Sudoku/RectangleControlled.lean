module

public import Sudoku.RectangleFrameTransfer
public import Sudoku.RectangleRestore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Domination of a scalar observable under both partial-stack averages -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Mesh AnalyticWeights Real Metric Function
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {G : Array m k → ℂ} {f : Placement m h} {C : ℝ}
  {x p d : Fin q → ℂ} {S : Finset (Index m k)} {w : Array m k} {ζ : ℂ}

structure Controlled (f : Placement m h) (C : ℝ) (G : Array m k → ℂ) : Prop where
  nonneg : 0 ≤ C
  invariant : Invariant G
  bound : ∀ z, Disc (64*radius m) (cutoff m) z → ‖G z‖ ≤ ‖ratio f z‖ * C
  analytic : ∀ {U : Set ℂ} {Z : ℂ → Array m k},
    (∀ e, DifferentiableOn ℂ (fun a ↦ Z a e) U) →
    (∀ a ∈ U, psi h (Z a) ≠ 0) → DifferentiableOn ℂ (fun a ↦ G (Z a)) U

theorem Controlled.on_region (H : Controlled f C G) (hh : h < m) (hk : k < m)
    {z : Array m k} (hz : z ∈ region m k) : ‖G z‖ ≤ ‖ratio f z‖ * C := by
  obtain ⟨a,ha,_,F,hF,hu,hv⟩ := hz
  have hs : Rect.Stable {t : Array m k | ‖G t‖ ≤ ‖ratio f t‖ * C} := by
    intro l u h t
    simp only [Set.mem_ofPred_eq,H.invariant l u h,ratio_invariant hh hk f l u h]
  apply (gauge_stable hs a ha).mp
  exact H.bound _ ⟨F,hF,fun e he ↦ (hu e he).trans
    (le_mul_of_one_le_left (by unfold radius growth; positivity) (by norm_num)),hv⟩

theorem Controlled.patch_diff (H : Controlled f C G) (hm : 2 ≤ m) (hh : h < m)
    (hk : k < m) (hg : 10^16 ≤ growth m) (hw : ∀ e, ‖w e‖ = 1)
    (hs : Rect.cost (big S w) < cutoff m) {U : Set ℂ} {Z : ℂ → Array m k}
    (hd : ∀ e, DifferentiableOn ℂ (fun a ↦ Z a e) U)
    (hz : ∀ a ∈ U, ∀ e, ‖Z a e-1‖ ≤ 64*radius m) :
    DifferentiableOn ℂ (fun a ↦ G (patch S w (Z a))) U := by
  apply H.analytic (Z := fun a ↦ patch S w (Z a))
  · intro e
    by_cases he : e ∈ S
    · simp only [patch,ite_eq_left he]; exact differentiableOn_const _
    simpa only [patch,ite_eq_right he] using hd e
  intro a ha
  exact ((freeze_disc hw S (hz a ha)).nonzero hm hh hk (by unfold radius growth; positivity)
    ((enlarged_small hg hs).trans (by norm_num)) f).2

theorem combine_inside (hk : k < m) {v : Fin m → ℂ} {y : Ordinary m k → ℂ}
    (hv : inside 1 (rowRadius m k) v) (hy : inside 1 (radius m) y) :
    ∀ e, ‖combine v y e-1‖ ≤ 64*radius m := by
  rintro ⟨_|i,c⟩
  · exact row_inside hk hv c
  simpa only [combine,dist_eq_norm_sub] using (mem_ball.mp (hy (i,c))).le

private theorem row_charge (S : Finset (Index m k)) (w : Array m k) (v : Fin m → ℂ) :
    2*(2*10^18*((m-k:ℕ):ℝ)) *
      (∑ j ∈ rowSet S, max (64*rowRadius m k) ‖refRow S w v j-1‖ ^ 2) ≤
      ∑ e ∈ S, siteEnergy e (w e) := by
  let g := fun j : Fin m ↦ ((none,j) : Index m k)
  have hs : (rowSet S).image g ⊆ S := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hj).2
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (f := fun e ↦ siteEnergy e (w e))
    (fun _ _ _ ↦ by unfold siteEnergy; positivity))
  rw [sum_image (by intro i _ j _ he; exact congrArg Prod.snd he),mul_sum]
  apply sum_le_sum
  intro j hj
  have he : ‖refRow S w v j-1‖ ≤ ‖w (none,j)-1‖ := by
    simp only [refRow,ite_eq_left (mem_filter.mp hj).2]
    split <;> simp
  simp only [siteEnergy,g,siteRadius,copies,show (2:ℝ)*(2*10^18*((m-k:ℕ):ℝ)) =
    4*10^18*((m-k:ℕ):ℝ) by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_right (norm_nonneg _))
    (max_le_max le_rfl he) _) (by positivity)

theorem Controlled.frozen (H : Controlled f C G) (hm : 2 ≤ m) (hh : h < m)
    (hk : k < m) (hg : 10^16 ≤ growth m) (hw : ∀ e, ‖w e‖ = 1)
    (hs : Rect.cost (big S w) < cutoff m)
    (hp : LocalLaw x p 1 (radius m)) (hd : LocalLaw x d 1 (rowRadius m k)) :
    ‖nested k x p d (fun z ↦ G (patch S w z))‖ ≤
      ‖joint k f x p d 1‖ * C * ∏ e ∈ S, insertion e (w e) := by
  let F (v : Fin m → ℂ) (y : Ordinary m k → ℂ) := G (patch S w (combine v y))
  have ho (v) (hv : inside 1 (rowRadius m k) v) : regular 1 (radius m) (F v) := by
    intro y hy j
    let _ : DecidableEq (Ordinary m k) := fun a b ↦ Classical.propDecidable (a = b)
    apply H.patch_diff hm hh hk hg hw hs (Z := fun a ↦ combine v (update y j a))
    · rintro ⟨_|i,c⟩
      · exact differentiableOn_const _
      simp only [combine]
      by_cases he : (i,c) = j
      · simp only [he,update_self]; exact differentiableOn_id
      simp only [update_of_ne he]; exact differentiableOn_const _
    exact fun a ha ↦ combine_inside hk hv (hy.update_mem ha)
  have hr : regular 1 (rowRadius m k) (fun v ↦ partialAvg x p univ (F v) 1) := by
    intro v hv j a ha
    let _ : DecidableEq (Fin m) := fun a b ↦ Classical.propDecidable (a = b)
    refine (hp.partial_diff (a := a) (f := fun b ↦ F (update v j b)) ?_ univ).differentiableWithinAt
    intro y hy
    refine (H.patch_diff hm hh hk hg hw hs (Z := fun b ↦ combine (update v j b) y)
      ?_ ?_).differentiableAt (isOpen_ball.mem_nhds ha)
    · rintro ⟨_|i,c⟩
      · simp only [combine]
        by_cases he : c = j
        · simp only [he,update_self]; exact differentiableOn_id
        simp only [update_of_ne he]; exact differentiableOn_const _
      exact differentiableOn_const _
    exact fun b hb ↦ combine_inside hk (hv.update_mem hb) hy
  have ha := peak_admissible hg hk (a := 1) (by simp; linarith [logRadius_large hg])
  have hs' := ha.row
  rw [norm_one,one_mul] at hs'
  rw [mul_assoc]
  apply hd.dominated (A := C * ∏ e ∈ S, insertion e (w e)) (row_stable hm hh hk hp hd.pos ha f) hr
    (mul_nonneg H.nonneg (prod_nonneg fun _ _ ↦ (exp_pos _).le)) _ univ (one_inside hd.pos)
  intro v hv
  have ht : 64*radius m < 1/10^9 := by
    have hu : radius m ≤ 1/growth m := one_div_le_one_div_of_le (by linarith)
      (le_self_pow₀ (by linarith) (by decide : 9 ≠ 0))
    linarith [one_div_le_one_div_of_le (by norm_num) hg]
  have hb := refRow_le (row_inside hk hv) S w
  have hu : Small (refRow S w v) := fun i ↦ by linarith [hb i]
  let B := exp (100000000*((Rect.cost (big S w):ℝ) + S.card))
  have hdv (y) (hy : inside 1 (radius m) y) :
      ‖F v y‖ ≤ ‖ordinary f 1 (refRow S w v) y‖ * (B*C) := by
    obtain ⟨T,hT,hl,he⟩ := freeze_disc hw S (combine_inside hk hv hy)
    apply (H.bound _ ⟨T,hT.trans hs.le,hl,he⟩).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (patch_compare hm hh hk hg hw hs (row_inside hk hv) hy f)
      H.nonneg
  apply (ordinaryAvg_bound hm hh hk hp ha.ordinary hu f (ho v hv)
    (mul_nonneg (exp_pos _).le H.nonneg) hdv).trans
  have hv' (i) : ‖v i-1‖ ≤ 64*rowRadius m k := by
    simpa [dist_eq_norm_sub] using (mem_ball.mp (hv i)).le
  have hf := (dummy_gradient hm hh hk hp ha.ordinary f).freeze hs' hv' (rowSet S)
    (v := refRow S w v) (fun i _ ↦ (hb i).trans_lt ht)
    (by intro i hi; simp [rowSet] at hi; simp [refRow,hi])
  have hl := hf.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (row_charge S w v))
    (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_right hl (mul_nonneg (exp_pos _).le H.nonneg)).trans_eq
  rw [insertion_prod,rowIntegrand,show expandRow 1 v = v by ext; simp [expandRow]]
  ring

theorem Controlled.restore (H : Controlled f C G) (hz : IsPrimitiveRoot ζ (m^6))
    (hm : 10^26 ≤ m) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) :
    ‖poisson ζ (m^6) h ((Rect.raw m k).indicator G)‖ ≤ ‖peak k f ζ 1‖ * C * 2 := by
  have hp : 0 < m := by omega
  obtain ⟨ho,hd⟩ := peak_laws hz (by omega) hg hl hh hk
  let P := nearProduct (k := k) (m := m) (q := m^6) ζ h
  let D := fullProduct (k := k) (m := m) (q := m^6) ζ h - P
  let B := fun (e : Index m k) (i : Fin (m^6)) ↦ insertion e (meshPoint ζ i)
  let F := fun t : Index m k → Fin (m^6) ↦ (Rect.raw m k).indicator G (phase ζ t)
  have hP (e) : ∑ i, P e i = 1 := by
    rcases e with ⟨_|i,j⟩
    · exact hd.mass
    exact ho.mass
  have hn : 0 ≤ ‖peak k f ζ 1‖ * C := mul_nonneg (norm_nonneg _) H.nonneg
  have hb (S : Finset (Index m k)) (v : Index m k → Fin (m^6)) :
      ‖productMean P (fun t ↦ F (patch S v t))‖ ≤
        ‖peak k f ζ 1‖ * C * ∏ e ∈ S, B e (v e) := by
    have he (t : Index m k → Fin (m^6)) : phase ζ (patch S v t) =
        patch S (phase ζ v) (phase ζ t) := by
      ext e; simp only [phase,patch]; split <;> rfl
    simp only [F,P,he,raw_patch (by omega : k < m)]
    split
    · next hs =>
      rw [near_nested (G := fun z ↦ G (patch S (phase ζ v) z))]
      have hw (e) : ‖phase ζ v e‖ = 1 := by simp [phase,hz.norm'_eq_one (by positivity)]
      exact H.frozen (by omega) hh (by omega) hg hw hs ho hd
    rw [norm_zero]
    exact mul_nonneg hn (prod_nonneg fun _ _ ↦ (exp_pos _).le)
  let i : Fin (m^6) := ⟨0,by positivity⟩
  have h0 : ‖productMean P F‖ ≤ ‖peak k f ζ 1‖ * C := by
    have he (t : Index m k → Fin (m^6)) : patch ∅ (fun _ ↦ i) t = t := by
      ext; simp [patch]
    simpa [he] using hb ∅ (fun _ ↦ i)
  have hf : productMean (P+D) F = poisson ζ (m^6) h ((Rect.raw m k).indicator G) := by
    rw [show P+D = fullProduct ζ h from add_sub_cancel _ _]
    exact full_product _ _ _ _
  rw [← hf,mul_two]
  apply (norm_le_norm_sub_add _ (productMean P F)).trans
  apply add_le_add _ h0
  apply (productMean_error i hP (B := B) hn (fun _ _ ↦ (exp_pos _).le)
    (site_discrepancy hz hm hg hl hh hk) F hb).trans
  apply mul_le_of_le_one_right hn
  apply (perturb_small (by omega) hg hl (by omega)).trans
  have hlm : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem Controlled.discard (H : Controlled f C G) [NeZero q] (hz : IsPrimitiveRoot ζ q)
    (hm : 100000000000 ≤ m) (hg : 10^16 ≤ growth m) (hl : log m ≤ growth m / 1000000)
    (hh : h < m) (hk : k+1 < m) (hq : 4*m^2 < q) :
    ‖poisson ζ q h ((region m k).indicator G) - poisson ζ q h ((Rect.raw m k).indicator G)‖ ≤
      exp (-(m:ℝ)*growth m/256) * C := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (absolute_discarded hz hm hg hl hh hk hq f)
    H.nonneg)
  rw [poisson,poisson,mass,mass,← sub_div,← sum_sub_distrib,norm_div,norm_pow,
    Complex.norm_natCast,div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t _
  let z := phase ζ t
  have hu (e) : ‖z e‖ = 1 := by simp [z,phase,hz.norm'_eq_one (NeZero.ne q)]
  rw [← sub_mul,discarded]
  by_cases hr : z ∈ Rect.raw m k
  · have hs := raw_subset hu hr
    rw [Set.indicator_of_mem hs,Set.indicator_of_mem hr,
      Set.indicator_of_mem hs,Set.indicator_of_mem hr]
    simp
  by_cases hs : z ∈ region m k
  · rw [Set.indicator_of_mem hs,Set.indicator_of_notMem hr,sub_zero,
      Set.indicator_of_mem hs,Set.indicator_of_notMem hr,sub_zero,norm_mul,norm_mul,
      mul_right_comm _ _ C]
    exact mul_le_mul_of_nonneg_right (H.on_region hh (by omega) hs) (norm_nonneg _)
  rw [Set.indicator_of_notMem hs,Set.indicator_of_notMem hr,
    Set.indicator_of_notMem hs,Set.indicator_of_notMem hr]
  simp

end
end
end Sudoku.Rect.Stack
