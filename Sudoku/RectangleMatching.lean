module

public import Sudoku.RectangleMoments
public import Sudoku.WordMatching

/-! # Mixed derivatives with unequal margins and forbidden columns -/

namespace Sudoku.Rect
@[expose] public section
open Mesh Finset
open scoped Classical
noncomputable section
variable {m k h n : ℕ}

def falling {J : Type} [DecidableEq J] (d : J → ℕ) (w : List J) :=
  ∏ j ∈ w.toFinset, ((d j).descFactorial (w.count j) : ℂ)

theorem falling_tuple {J : Type} [DecidableEq J] [Fintype J] (d : J → ℕ) (t : Fin n → J) :
    falling d (List.ofFn t).reverse = marginProduct d t := by
  rw [falling,prod_subset (subset_univ _)]
  · simp only [List.count_reverse,List.count_ofFn,multiplicityAt,marginProduct]
  intro j _ hj
  simp [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hj)]

def matching (a : ℕ) (r : Option (Fin k) → ℕ) (c : Fin m → ℕ) (w : List (Index m k)) :=
  falling r (w.map Prod.fst) * falling c (w.map Prod.snd) / (a.descFactorial w.length : ℂ)

theorem matching_tuple (a : ℕ) (r : Option (Fin k) → ℕ) (c : Fin m → ℕ)
    (t : Fin n → Index m k) :
    matching a r c (List.ofFn t).reverse =
      marginProduct r (Prod.fst ∘ t) * marginProduct c (Prod.snd ∘ t) / (a.descFactorial n : ℂ) := by
  simp only [matching,List.map_reverse,List.map_ofFn,falling_tuple,
    List.length_reverse,List.length_ofFn]

def tableMatching (h : ℕ) (w : List (Index m k)) :=
  matching (volume m h) (rows m k h) (cols m k h) w

def symbolMatching (a : ℕ) (w : List (Index m k)) :=
  matching a (copies a) (fun _ ↦ 1) w

def shiftedTable (h : ℕ) (z : Array m k) := psi h (1+z)
def shiftedFactor (f : Placement m h) (s : Symbol m) (z : Array m k) := factor f s (1+z)

theorem table_analytic (h : ℕ) : AnalyticAt ℂ (shiftedTable (m := m) (k := k) h) 0 := by
  unfold shiftedTable psi tablePoly monomial
  refine analyticAt_const.fun_mul (analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.fun_mul
    (analyticAt_fun_prod _ fun e _ ↦ ?_))
  exact (analyticAt_const.fun_add
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) e).analyticAt 0)).fun_pow _

theorem factor_analytic (f : Placement m h) (s : Symbol m) :
    AnalyticAt ℂ (shiftedFactor (k := k) f s) 0 := by
  unfold shiftedFactor factor monomial
  simp_rw [div_eq_mul_inv]
  refine (analyticAt_fun_sum _ fun _ _ ↦ analyticAt_fun_prod _ fun e _ ↦ ?_).fun_mul
    analyticAt_const
  exact (analyticAt_const.fun_add
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) e).analyticAt 0)).fun_pow _

theorem factor_zero (hk : k < m) (f : Placement m h) (s : Symbol m) :
    shiftedFactor (k := k) f s 0 = 1 := by
  simp [shiftedFactor,factor,monomial]
  rw [allowed_card]
  split <;> omega

theorem table_jet (hh : h < m) (hk : k < m) (w : List (Index m k))
    (hw : w.length ≤ volume m h) :
    wordJet (shiftedTable h) w = tableMatching h w := by
  have he := matching_tuple (volume m h) (rows m k h) (cols m k h) w.reverse.get
  rw [List.ofFn_get,List.reverse_reverse] at he
  rw [wordJet_get (table_analytic h),tableMatching,he]
  have hl := normalized_jet_with (label (rowEquiv hh hk)) (label (colEquiv hh hk))
    (r := rows m k h) (s := cols m k h) (freq_label _) (freq_label _)
    (by simpa using hw : w.reverse.length ≤ Fintype.card (Fin (volume m h))) w.reverse.get
  rw [Fintype.card_fin] at hl
  unfold shiftedTable
  simp_rw [psi_eq hh hk]
  exact hl

def columnMask (f : Placement m h) (s : Symbol m) (c : Fin m) :=
  if permits f s c then 1 else 0

theorem column_freq (f : Placement m h) (s : Symbol m) (c : Fin m) :
    freq (Subtype.val : Allowed f s → Fin m) c = columnMask f s c := by
  rw [freq_sum,columnMask]
  split
  next hc =>
    rw [sum_eq_single (⟨c,hc⟩ : Allowed f s)]
    · simp
    · intro d _ hd
      exact ite_eq_right fun h ↦ hd (Subtype.ext h)
    · simp
  next hc =>
    apply sum_eq_zero
    intro d _
    exact ite_eq_right fun h : d.val = c ↦ hc (h ▸ d.property)

theorem factor_jet (hk : k < m) (f : Placement m h) (s : Symbol m)
    (w : List (Index m k)) (hw : w.length ≤ size f s) :
    wordJet (shiftedFactor f s) w = matching (size f s) (copies (size f s)) (columnMask f s) w := by
  obtain ⟨b⟩ : Nonempty (Fin k ↪ Allowed f s) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,allowed_card]
    split <;> omega
  have hr (j : Option (Fin k)) : freq (slot b) j = copies (size f s) j := by
    cases j with
    | none => rw [freq_none]; rfl
    | some i => rw [freq_slot]; rfl
  have he := matching_tuple (size f s) (copies (k := k) (size f s)) (columnMask f s) w.reverse.get
  rw [List.ofFn_get,List.reverse_reverse] at he
  rw [wordJet_get (factor_analytic f s),he]
  unfold shiftedFactor
  simp_rw [factor_eq b]
  exact normalized_jet_with (slot b) Subtype.val (r := copies (size f s)) (s := columnMask f s)
    hr (column_freq f s) (by simpa using hw) _

end
end
end Sudoku.Rect
