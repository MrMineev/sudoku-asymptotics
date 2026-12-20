module

public import Sudoku.RectangleAllocation
import Mathlib.Tactic.Ring

/-! # The block permanent grouped by its joint frequency table -/

namespace Sudoku.Rect
@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section
variable {m k h : ℕ}

def rows (m k h : ℕ) (r : Option (Fin k)) := deg (target m k h) (.inl r)
def cols (m k h : ℕ) (c : Fin m) := deg (target m k h) (.inr c)
def volume (m h : ℕ) := m*(m^2-h)

theorem total (hh : h < m) (hk : k < m) {d : Index m k → ℕ} (hd : Margins h d) :
    ∑ e, d e = volume m h := by
  rw [Fintype.sum_prod_type,sum_comm]
  have he (c) : ∑ r, d (r,c) = m^2-h :=
    (congrFun hd (.inr c)).trans (target_col hh hk c)
  simp [he,volume]

theorem bounded (hh : h < m) (hk : k < m) {d : Index m k → ℕ} (hd : Margins h d)
    (e : Index m k) : d e ≤ m^2 := by
  have he : ∑ r, d (r,e.2) = m^2-h :=
    (congrFun hd (.inr e.2)).trans (target_col hh hk e.2)
  exact (single_le_sum (f := fun r ↦ d (r,e.2)) (fun _ _ ↦ Nat.zero_le _) (mem_univ e.1)).trans
    (he.le.trans (Nat.sub_le _ _))

def rowEquiv (hh : h < m) (hk : k < m) :
    Fin (volume m h) ≃ Slots (rows m k h) := Fintype.equivOfCardEq (by
  have ht := total (k := k) hh hk (d := target m k h) rfl
  rw [Fintype.sum_prod_type] at ht
  simp only [Slots,Fintype.card_sigma,Fintype.card_fin]
  exact ht.symm)

def colEquiv (hh : h < m) (hk : k < m) :
    Fin (volume m h) ≃ Slots (cols m k h) := Fintype.equivOfCardEq (by
  simp [Slots,Fintype.card_sigma,cols,target_col hh hk,volume]
  exact Fintype.card_fin _)

def matrix (hh : h < m) (hk : k < m) (z : Array m k) :=
  block (rowEquiv hh hk) (colEquiv hh hk) z

variable {A : Type} [Fintype A]

theorem freq_sum {I : Type} [DecidableEq I] (x : A → I) (i : I) :
    freq x i = ∑ s, if x s = i then 1 else 0 := by
  simp [freq,Fintype.card_subtype]

theorem freq_margins (h : ℕ) (x : A → Option (Fin k)) (y : A → Fin m) :
    Margins h (freq (fun s ↦ (x s,y s))) ↔ freq x = rows m k h ∧ freq y = cols m k h := by
  let d := freq (fun s ↦ (x s,y s))
  have hr (r) : deg d (.inl r) = freq x r := by
    simp only [d,deg,freq_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    by_cases he : x s = r <;> simp [he]
  have hc (c) : deg d (.inr c) = freq y c := by
    simp only [d,deg,freq_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    by_cases he : y s = c <;> simp [he]
  constructor
  · exact fun hd ↦ ⟨funext fun r ↦ (hr r).symm.trans (congrFun hd (.inl r)),
      funext fun c ↦ (hc c).symm.trans (congrFun hd (.inr c))⟩
  · rintro ⟨hx,hy⟩
    funext l
    rcases l with r|c
    · exact (hr r).trans (congrFun hx r)
    · exact (hc c).trans (congrFun hy c)

theorem prod_alloc (x : A → Index m k) (z : Array m k) :
    ∏ s, z (x s) = monomial z (freq x) := by
  rw [← Fintype.prod_fiberwise x (fun s ↦ z (x s)),monomial]
  apply prod_congr rfl
  intro e _
  trans ∏ _ : {s // x s = e}, z e
  · exact prod_congr rfl fun s _ ↦ congrArg z s.property
  rw [prod_const,card_univ]; rfl

theorem table_select (hh : h < m) (hk : k < m) (d : Index m k → ℕ) (g : (Index m k → ℕ) → ℂ) :
    (if Margins h d then g d else 0) =
      ∑ t ∈ tables m k h, if d = counts t then g (counts t) else 0 := by
  by_cases hd : Margins h d
  · let t : Table m k := fun e ↦ ⟨d e,Nat.lt_succ_of_le (bounded hh hk hd e)⟩
    have he : d = counts t := rfl
    rw [ite_eq_left hd,sum_eq_single t]
    · rw [ite_eq_left he]; rfl
    · intro u _ hu
      exact ite_eq_right (fun h ↦ hu (funext fun e ↦ Fin.ext (congrFun h.symm e)))
    · exact fun hn ↦ (hn (mem_filter.mpr ⟨mem_univ _,hd⟩)).elim
  · rw [ite_eq_right hd]
    symm
    apply sum_eq_zero
    intro t ht
    exact ite_eq_right fun (he : d = counts t) ↦ hd (he.symm ▸ (mem_filter.mp ht).2)

theorem table_sum (hh : h < m) (hk : k < m) (z : Array m k) :
    (∑ x : Fin (volume m h) → Index m k, if Margins h (freq x) then
      monomial z (freq x) else 0) =
    ∑ t ∈ tables m k h, (volume m h).factorial / fac (counts t) * monomial z (counts t) := by
  simp_rw [fun d ↦ table_select hh hk d (monomial z)]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have hd := total hh hk (d := counts t) (mem_filter.mp ht).2
  have he := sum_frequency (A := Fin (volume m h)) (counts t)
    (hd.trans (Fintype.card_fin _).symm)
  rw [Fintype.card_fin] at he
  rw [← he,sum_mul]
  simp only [ite_mul,one_mul,zero_mul]

theorem split_alloc [DecidableEq A] (h : ℕ) (z : Array m k) :
    (∑ x : A → Option (Fin k), if freq x = rows m k h then
      (∑ y : A → Fin m, if freq y = cols m k h then ∏ s, z (x s,y s) else 0) else 0) =
    (∑ x : A → Index m k, if Margins h (freq x) then monomial z (freq x) else 0) := by
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow A
      (fun _ ↦ Option (Fin k)) (fun _ ↦ Fin m)).symm
      (fun x ↦ if Margins h (freq x) then monomial z (freq x) else 0),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change _ = ∑ y : A → Fin m, if Margins h (freq fun i ↦ (x i,y i)) then
    monomial z (freq fun i ↦ (x i,y i)) else 0
  by_cases hx : freq x = rows m k h <;> simp [freq_margins,hx,← prod_alloc]

theorem matrix_tables (hh : h < m) (hk : k < m) (z : Array m k) :
    (volume m h).factorial * (matrix hh hk z).permanent =
      fac (rows m k h) * fac (cols m k h) *
        ∑ t ∈ tables m k h, (volume m h).factorial / fac (counts t) * monomial z (counts t) := by
  have he := block_lift (rowEquiv hh hk) (colEquiv hh hk) z
  rw [Fintype.card_fin] at he
  rw [matrix,← he,← table_sum hh hk,← split_alloc]

end
end
end Sudoku.Rect
