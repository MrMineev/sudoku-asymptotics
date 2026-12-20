module

public import Sudoku.RectangleLevy
public import Sudoku.DiscEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sparse-disc coefficient bound for every mask -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Network.Letters Real Mesh
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {z : Array m k} {c : Centre m k}
  {a : Line m k → ℂ} {L : ℝ}

def award (hk : k ≤ m) (z : Array m k) (d : ℕ) (y : Fin m) :=
  if d ≤ 2 then 1 / √m else manyWeight hk z d y

def allowance (m d : ℕ) := if d ≤ 2 then (3:ℝ) else Network.Disc.reserve m d

theorem award_nn (hk : k ≤ m) (z : Array m k) (d : ℕ) (y : Fin m) :
    0 ≤ award hk z d y := by
  unfold award
  split
  · positivity
  exact (sqrt_nonneg _).trans (many_floor hk z d y)

theorem award_budget (hm : 0 < m) (hk : k ≤ m) (hg : 10^16 ≤ growth m)
    (hz : Disc (64*radius m) (cutoff m) z) (d : ℕ) :
    (d:ℝ) + ∑ y, (award hk z d y)^2 ≤ allowance m d := by
  by_cases h : d ≤ 2
  · simp only [award,allowance,ite_eq_left h,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,div_pow,one_pow,sq_sqrt (Nat.cast_nonneg m),
      mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    linarith [show (d:ℝ) ≤ 2 by exact_mod_cast h]
  simp only [award,allowance,ite_eq_right h,Network.Disc.reserve,ite_eq_right (by omega : d ≠ 2)]
  exact many_budget hm hk hg hz d

theorem award_floor (hm : 0 < m) (hk : k ≤ m) (z : Array m k) {d : ℕ} (hd : 0 < d)
    (y : Fin m) : 1 ≤ manyWeight hk z d y * (1+m) := by
  have ht : 1/(m:ℝ) ≤ √(d / ((m:ℝ)/1024)) := by
    rw [le_sqrt (by positivity) (by positivity)]
    field_simp
    have hu : (1:ℝ) ≤ d*m := by exact_mod_cast Nat.mul_pos hd hm
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right (ht.trans (many_floor hk z d y))
    (by positivity : (0:ℝ) ≤ 1+m))
  field_simp
  linarith

def awards (hk : k ≤ m) (z : Array m k) (q : Mask m) (s : Symbol m) :=
  award hk z (Network.active q s).card

theorem all_charge (hm : 2 ≤ m) (hk : k < m) (d : Fin m)
    (ha : ∀ l, a l ≠ 0) (hu : ∀ l, ‖a l‖ ≤ 5/4)
    (hc : Centred (gauge a z) L) (hL : 0 ≤ L) (hl : L ≤ 7)
    (f : Placement m h) (σ : BoxOrder m h) (p : Marks m k) (u : Network.Labels m)
    (s : Symbol m) :
    let q := pad hk.le p
    let I := Network.active q s
    ‖markRatio (permuted f σ) z (common (gauge a z)) p (front hk.le u) s‖ ≤
      ((manyCost / m)^I.card * rebate m I.card *
        soloProduct (awards hk.le z q s) I (requests u s)) *
        levy (permuted f σ) s I (requests u s) := by
  intro q I
  obtain ⟨b,_⟩ := generating_permanents hk (permuted f σ) z
  have hp : 0 ≤ manyCost := by norm_num [manyCost,Plan.constant]
  by_cases ht : I.card ≤ 2
  · have he : awards hk.le z q s = fun _ ↦ 1 / √m := funext fun _ ↦ ite_eq_left ht
    rw [he,← mark_gauge (b s) a ha]
    apply (small_charge hk.le d (by norm_num [manyCost,Plan.constant] : 120000000 ≤ manyCost)
      (centred_single hm hk hL hl hc f) (centred_pair hm hk hc hL hl f) σ p u s ht).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by positivity) (rebate_nn ..))
      (solo_nonneg (fun _ ↦ by positivity) _ _))
    split
    next hs =>
      have hn : I.Nonempty := card_pos.mp (by rw [show I.card = 1 from (mem_filter.mp hs).2]; decide)
      rw [chosen,dite_eq_left hn]
      exact levy_single _ _ hn.choose_spec _
    exact levy_one ..
  have hi : 0 < I.card := by omega
  have he : awards hk.le z q s = manyWeight hk.le z I.card := funext fun _ ↦ ite_eq_right ht
  rw [he,rebate,ite_eq_right (by omega : I.card ≠ 1),mul_one,mul_assoc]
  apply (many_ratio hm hk.le ha hu hc hL hl (b s) p u hi).trans
  exact mul_le_mul_of_nonneg_left (restricted_le _ _ _ _
    (fun _ ↦ (sqrt_nonneg _).trans (many_floor hk.le z _ _))
    (award_floor (by omega) hk.le z hi)) (by positivity)

def scaleCost := manyCost * (exp 1 * 2)
def allScale (q : Mask m) :=
  (scaleCost / m)^markCount q * (1 / √m)^(singles q).card

theorem all_coefficient (hm : 2 ≤ m) (hk : k < m) (d : Fin m)
    (ha : ∀ l, a l ≠ 0) (hu : ∀ l, ‖a l‖ ≤ 5/4)
    (hc : Centred (gauge a z) L) (hL : 0 ≤ L) (hl : L ≤ 7)
    (f : Placement m h) (p : Marks m k) (u : Network.Labels m) :
    let q := pad hk.le p
    ‖coefficient f z (common (gauge a z)) p (front hk.le u)‖ ≤
      allScale q * factors q (awards hk.le z q) (Letters.restrict d q u) := by
  intro q
  let B (s) := (manyCost / m)^(Network.active q s).card * rebate m (Network.active q s).card *
    soloProduct (awards hk.le z q s) (Network.active q s) (requests u s)
  have hp : 0 ≤ manyCost := by norm_num [manyCost,Plan.constant]
  have hb (s) : 0 ≤ B s := mul_nonneg (mul_nonneg (by positivity) (rebate_nn ..))
    (solo_nonneg (award_nn hk.le z _) _ _)
  apply le_trans (b := (∏ s, B s) * (exp 1 * 2)^markCount q)
  · rw [coefficient,norm_mul,norm_inv,Complex.norm_natCast]
    apply le_trans _ (mul_le_mul_of_nonneg_left (levy_orders f q (requests u))
      (prod_nonneg fun s _ ↦ hb s))
    rw [mul_expect,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro σ _
    rw [localRatio,norm_prod]
    apply (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun s _ ↦
      all_charge hm hk d ha hu hc hL hl f σ p u s)).trans_eq
    rw [prod_mul_distrib]
  unfold B
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,sum_active,rebate_prod,
    mul_right_comm,allScale,scaleCost,mul_div_right_comm,mul_pow (_ / _),mul_right_comm
      ((manyCost / m)^markCount q)]
  apply le_of_eq
  congr 1
  apply prod_congr rfl
  intro s _
  apply solo_local
  intro i hi
  simp [Letters.restrict,trim,requests,show s ∈ q i from (mem_filter.mp hi).2]

end
end
end Sudoku.Rect.Stack
