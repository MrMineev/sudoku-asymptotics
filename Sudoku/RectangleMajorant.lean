module

public import Sudoku.RectangleAllMarks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A product majorant with an inverse power for each singleton symbol -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Network.Letters Real Mesh
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {z : Array m k} {c : Centre m k}

def slotPrice (m : ℕ) := scaleCost^2 * exp 1 / m

def symbolCost (m a : ℕ) := if a = 1 then 12 / (m:ℝ) else Network.Disc.column m a

def allMajorant (q : Mask m) :=
  slotPrice m ^ markCount q * Masking.weight (Masking.rows m) (symbolCost m) q

theorem symbolCost_nn (m a : ℕ) : 0 ≤ symbolCost m a := by
  unfold symbolCost
  split
  · positivity
  exact Network.Disc.column_nn ..

theorem allMajorant_nn (q : Mask m) : 0 ≤ allMajorant q :=
  mul_nonneg (by unfold slotPrice; positivity) (mul_nonneg
    (prod_nonneg fun _ _ ↦ Masking.rows_nn _ _) (prod_nonneg fun _ _ ↦ symbolCost_nn _ _))

theorem symbolCost_eq (m a : ℕ) :
    symbolCost m a = rebate m a ^ 2 * (4 * allowance m a)^a := by
  by_cases h : a = 1
  · rw [h,symbolCost,rebate,allowance,ite_eq_left rfl,ite_eq_left rfl,
      ite_eq_left (by decide : 1 ≤ 2),pow_one,div_pow,one_pow,sq_sqrt (Nat.cast_nonneg m)]
    ring
  have he : a ≤ 2 → a = 0 ∨ a = 2 := by omega
  simp only [symbolCost,Network.Disc.column,rebate,ite_eq_right h,one_pow,one_mul]
  by_cases ht : a ≤ 2
  · rcases he ht with rfl | rfl <;> norm_num [allowance,Network.Disc.reserve]
  rw [allowance,ite_eq_right ht]

theorem all_algebra (hm : 0 < m) (q : Mask m) (hr : ∀ i, (q i).card ≠ 1) :
    allScale q ^ 2 * ((∏ s, (4 * allowance m (Network.active q s).card)^(Network.active q s).card) *
      ((m * exp 1)^markCount q * ∏ i, rowWeight m (q i).card)) = allMajorant q := by
  have hp : slotPrice m = (scaleCost / m)^2 * (m * exp 1) := by
    unfold slotPrice; field_simp
  simp only [allScale,allMajorant,Masking.weight,hp,Masking.rows,hr,ite_false,symbolCost_eq,
    prod_mul_distrib,mul_pow,pow_right_comm (scaleCost / m)]
  rw [← rebate_prod,prod_pow]
  ring

theorem vector_zero (hk : k ≤ m) (p : Marks m k) (i : Fin m)
    (hi : (pad hk p i).card = 1) : massSq (vector f z c) p = 0 := by
  obtain ⟨l,rfl⟩ := (splitRows hk).surjective i
  cases l with
  | inr i => simp at hi
  | inl i =>
    rw [pad_left] at hi
    have he (x y) : response p x y = 0 := prod_eq_zero (mem_univ i)
      (by simp [component_singleton hi])
    simp [massSq,vector,he]

def CoefficientControl (hk : k ≤ m) (d : Fin m) (f : Placement m h)
    (z : Array m k) (c : Centre m k) :=
  ∀ p : Marks m k, ∀ u : Network.Labels m,
    ‖coefficient f z c p (front hk u)‖ ≤ allScale (pad hk p) *
      factors (pad hk p) (awards hk z (pad hk p)) (Letters.restrict d (pad hk p) u)

theorem disc_control (hm : 2 ≤ m) (hg : 10^16 ≤ growth m) (hk : k < m)
    (hz : Disc (64*radius m) (cutoff m) z) (f : Placement m h) :
    ∃ c, ∀ d, CoefficientControl hk.le d f z c := by
  obtain ⟨a,ha,hu,L,hL,hl,hc⟩ := scaled_disc_norm hg hk hz
  exact ⟨common (gauge a z),fun d p u ↦ all_coefficient hm hk d ha hu hc hL hl f p u⟩

theorem disc_energy (hm : 2 ≤ m) (hg : 10^16 ≤ growth m) (hk : k < m)
    (hz : Disc (64*radius m) (cutoff m) z) (f : Placement m h) :
    ∃ c, ∀ p : Marks m k, massSq (vector f z c) p ≤ allMajorant (pad hk.le p) := by
  obtain ⟨c,hc⟩ := disc_control hm hg hk hz f
  refine ⟨c,?_⟩
  intro p
  by_cases hr : ∀ i, (pad hk.le p i).card ≠ 1
  · let d : Fin m := ⟨0,by omega⟩
    apply (padded_contraction hk.le d (vector f z c) p (coefficient f z c p) (fun _ ↦ rfl)
      (awards hk.le z (pad hk.le p)) (fun _ ↦ award_nn hk.le z _)
      (fun s ↦ allowance m (Network.active (pad hk.le p) s).card)
      (fun _ ↦ award_budget (Fin.pos d) hk.le hg hz _) _ (hc d p)).trans_eq
    rw [← pad_total hk.le p]
    exact all_algebra (Fin.pos d) _ hr
  push Not at hr
  obtain ⟨i,hi⟩ := hr
  rw [vector_zero hk.le p i hi]
  exact allMajorant_nn _

end
end
end Sudoku.Rect.Stack
