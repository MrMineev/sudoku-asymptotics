module

public import Sudoku.RectangleRecursion
public import Sudoku.ScaledTerms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # A single integer circuit for the numerator of the rectangle error -/

namespace Sudoku.Rect.Circuit
@[expose] public section
open Finset Mesh
variable {m k h n b : ℕ}

def rows : (b : ℕ) → List (Fin b → Option (Fin 3))
  | 1 => [![none], ![some 0]]
  | 2 => [![none,none], ![none,some 0], ![some 0,none], ![some 0,some 0], ![some 0,some 1]]
  | 3 => [![none,none,none], ![none,none,some 0], ![none,some 0,none],
          ![none,some 0,some 0], ![none,some 0,some 1],
          ![some 0,none,none], ![some 0,none,some 0], ![some 0,none,some 1],
          ![some 0,some 0,none], ![some 0,some 0,some 0], ![some 0,some 0,some 1],
          ![some 0,some 1,none], ![some 0,some 1,some 0], ![some 0,some 1,some 1],
          ![some 0,some 1,some 2]]
  | _ => []

def reps (b : ℕ) :=
  (((rows b).product (Formula.labels b)).map (fun ab i ↦ (ab.1 i,ab.2 i))).filter
    (fun p ↦ decide (Function.Injective p))

set_option maxHeartbeats 4000000 in
theorem reps_spec (hb : b ∈ Icc 1 3) :
    (reps b).Nodup ∧ (reps b).toFinset = patterns b := by
  obtain ⟨l,u⟩ := mem_Icc.mp hb
  interval_cases b <;> decide +kernel

def total {I : Type} (f : I → Circuit) : List I → Circuit
  | [] => 0
  | i :: l => f i + total f l

theorem ev_total {I : Type} [DecidableEq I] (m k h : ℕ) (f : I → Circuit)
    {l : List I} (hl : l.Nodup) :
    (total f l).ev m k h = ∑ i ∈ l.toFinset, (f i).ev m k h := by
  rw [List.sum_toFinset _ hl]
  clear hl
  induction l <;> simp_all [total]

noncomputable def weight (p : Fin b → Index 3 3) :=
  ff K 0 (ordinaryCount (Prod.fst ∘ p)) * ff M 0 (labelSet (Prod.snd ∘ p)).card

noncomputable def shape (n b : ℕ) :=
  total (fun z ↦ num (Formula.orders z) * total (fun p ↦
    weight p * term (List.ofFn (p ∘ z)).reverse) (reps b)) (Formula.shapeList b n)

theorem ev_shape (hm : 12 ≤ m) (hh : h < m) (hk : k+1 < m)
    (hn : n ≤ 6) (hb : b ∈ Icc 1 3) :
    (shape n b).ev m k h = (clearBase m k h : ℂ)^n * patternSum m k h n b := by
  obtain ⟨hd,he,_⟩ := Formula.shapeList_spec hb hn
  obtain ⟨hr,hp⟩ := reps_spec hb
  have hu : k < m := by omega
  rw [shape,ev_total _ _ _ _ hd,he,patternSum,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [ev_mul,ev_num,Formula.orders_eq,ev_total _ _ _ _ hr,hp,mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  rw [ev_mul,weight,ev_mul,ev_ff (ev_K hh hu),ev_ff (ev_M m k h),
    ev_term hm hh hk hn,choices,mul_left_comm]

noncomputable def jet (n : ℕ) := num 6 * shape n 1 + num 3 * shape n 2 + shape n 3

theorem ev_jet (hm : 12 ≤ m) (hh : h < m) (hk : k+1 < m) (hn : n ≤ 6) :
    (jet n).ev m k h = 6 * (clearBase m k h : ℂ)^n * compressedJet m k h n := by
  simp only [jet,ev_add,ev_mul,ev_num,ev_shape hm hh hk hn (by decide : 1 ∈ Icc 1 3),
    ev_shape hm hh hk hn (by decide : 2 ∈ Icc 1 3),
    ev_shape hm hh hk hn (by decide : 3 ∈ Icc 1 3),compressedJet]
  push_cast
  ring

def scale := base * mean

theorem ev_scale (hh : h < m) (k : ℕ) : scale.ev m k h = clearBase m k h := by
  rw [scale,ev_mul,ev_base hh,ev_mean hh,clearBase,Nat.cast_mul]

/-- The common integer multiplier is the lcm of all denominators after
accounting for the factor of six in each jet. -/
noncomputable def cumulant :=
  num 2160 * scale.power 4 * jet 2 + num 720 * scale.power 3 * jet 3 +
    num 180 * scale.power 2 * jet 4 + num 36 * scale * jet 5 + num 6 * jet 6 -
    num 90 * scale.power 2 * (jet 2).power 2 - num 60 * scale * jet 2 * jet 3 -
    num 15 * jet 2 * jet 4 - num 10 * (jet 3).power 2 + num 5 * (jet 2).power 3

theorem ev_cumulant (hm : 12 ≤ m) (hh : h < m) (hk : k+1 < m) :
    cumulant.ev m k h = 25920 * (clearBase m k h : ℂ)^6 * logPolynomial (compressedJet m k h) := by
  simp only [cumulant,ev_add,ev_sub,ev_mul,ev_power,ev_num,ev_scale hh,
    ev_jet hm hh hk (by decide : 2 ≤ 6),ev_jet hm hh hk (by decide : 3 ≤ 6),
    ev_jet hm hh hk (by decide : 4 ≤ 6),ev_jet hm hh hk (by decide : 5 ≤ 6),
    ev_jet hm hh hk le_rfl,logPolynomial]
  push_cast
  ring

def target :=
  let z := T*(1-T)
  K*D*D*(num 3*M + num 2 - num 6*M*M) + num 6*M*K*D*z + num 3*M*z*z

theorem ev_target (hh : h < m) (hk : k+1 < m) :
    target.ev m k h = 12 * (rowMean m k h : ℂ)^2 * correction m k h := by
  have hu : k < m := by omega
  have hp : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : (gap m k h:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (gap_bounds hh hk).1).ne'
  rw [← ev_mean hh k,mean,ev_mul,ev_M,ev_D]
  simp only [target,ev_add,ev_mul,ev_sub,ev_one,ev_num,ev_M,ev_K hh hu,ev_D,ev_T,
    correction,show (h:ℝ)/m = fraction m h from rfl,← gap_eq hh hu]
  push_cast
  field_simp
  ring

noncomputable def residual := cumulant - num 2160 * base.power 6 * mean.power 4 * target

theorem residual_represents : Represents residual.poly 25920 := by
  intro m k h hm hh hk
  change residual.ev m k h = _
  rw [residual,ev_sub,ev_cumulant hm hh hk,ev_mul,ev_mul,ev_mul,ev_num,ev_power,
    ev_base hh,ev_power,ev_mean hh,ev_target hh hk,clearBase,Nat.cast_mul]
  push_cast
  ring

theorem compressed_of_residual (hp : LowDegree residual.poly) : CompressedEstimate :=
  compressed_of_degree (by decide) hp residual_represents

end
end Sudoku.Rect.Circuit
