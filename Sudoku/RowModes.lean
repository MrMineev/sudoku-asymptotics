module

public import Sudoku.TableAverage
import Mathlib.Tactic.Ring

/-! # The Fourier support of an invariant test function

Each row of a surviving mode has total degree `m²`. This permits a
separate Taylor cutoff in every cell without changing the answer.
-/

namespace Sudoku.Mesh
@[expose] public section
open Finset
noncomputable section
variable {m q : ℕ} {ζ : ℂ} {F : (Cell m → ℂ) → ℂ}

def monomial (d : Cell m → ℕ) (z : Cell m → ℂ) := ∏ e, z e ^ d e

def mode (ζ : ℂ) (q : ℕ) (F : (Cell m → ℂ) → ℂ) (d : Cell m → ℕ) :=
  ∑ k : Cell m → Fin q, F (phase ζ k) *
    (monomial d (phase ζ k) / monomial (fun _ ↦ m) (phase ζ k))

def rowDegree (d : Cell m → ℕ) (i : Fin m) := ∑ j, d (i,j)

private theorem row_scale (d : Cell m → ℕ) (z : Cell m → ℂ) (i : Fin m) (u : ℂ) :
    monomial d (rescale z (fun r ↦ if r = i then u else 1) (fun _ ↦ 1)) =
      monomial d z * u ^ rowDegree d i := by
  simp only [monomial, rescale, mul_one, mul_pow, prod_mul_distrib]
  congr 1
  rw [Fintype.prod_prod_type]
  trans ∏ r, if r = i then u ^ rowDegree d r else 1
  · apply prod_congr rfl
    intro r _
    by_cases h : r = i <;> simp [h, rowDegree, prod_pow_eq_pow_sum]
  exact Fintype.prod_ite_eq' i (fun r ↦ u ^ rowDegree d r)

theorem mode_rows (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q)
    (hf : GaugeInvariant F) {d : Cell m → ℕ} (hne : mode ζ q F d ≠ 0)
    (i : Fin m) (hd : rowDegree d i < q) : rowDegree d i = m ^ 2 := by
  have hmq := (Nat.pow_le_pow_right hm (by decide : 2 ≤ 3)).trans_lt hq
  have hq' : 1 < q := lt_of_le_of_lt (Nat.one_le_pow 2 m hm) hmq
  let _ : NeZero q := ⟨by omega⟩
  let a : Shifts m q := fun r ↦ if r = i then ⟨1,hq'⟩ else 0
  let b : Shifts m q := fun _ ↦ 0
  have ha : linePhase ζ a = fun r ↦ if r = i then ζ else 1 := by
    funext r
    by_cases h : r = i <;> simp [linePhase, a, h]
  have hb : linePhase ζ b = fun _ ↦ 1 := by funext r; simp [linePhase,b]
  have hn (x : Shifts m q) (r) : linePhase ζ x r ≠ 0 :=
    pow_ne_zero _ (hz.ne_zero (NeZero.ne q))
  have he : mode ζ q F d = mode ζ q F d * (ζ ^ rowDegree d i / ζ ^ (m ^ 2)) := by
    let shift : Cell m → Fin q := fun e ↦ a e.1 + b e.2
    unfold mode
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight shift)]
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    rw [phase_shift hz a b, hf _ _ _ (hn a) (hn b), ha, hb, row_scale, row_scale,
      show rowDegree (m := m) (fun _ ↦ m) i = m^2 by simp [rowDegree,sq]]
    ring
  have ho := mul_left_cancel₀ hne ((mul_one (mode ζ q F d)).trans he)
  exact hz.pow_inj hd hmq ((div_eq_one_iff_eq
    (pow_ne_zero _ (hz.ne_zero (NeZero.ne q)))).mp ho.symm)

theorem mode_total (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q)
    (hf : GaugeInvariant F) {d : Cell m → ℕ} (hne : mode ζ q F d ≠ 0)
    (hd : ∀ e, d e ≤ m ^ 2) : ∑ e, d e = m ^ 3 := by
  have hr (i) : rowDegree d i = m^2 := by
    apply mode_rows hm hz hq hf hne
    apply lt_of_le_of_lt _ hq
    exact (sum_le_sum (s := univ) (fun j _ ↦ hd (i,j))).trans_eq
      (by simp [pow_succ'])
  rw [Fintype.sum_prod_type]
  unfold rowDegree at hr
  simp [hr, pow_succ']

theorem mode_cell (hm : 0 < m) (hz : IsPrimitiveRoot ζ q) (hq : m ^ 3 < q)
    (hf : GaugeInvariant F) {d : Cell m → ℕ} (hne : mode ζ q F d ≠ 0)
    (hd : ∑ e, d e = m ^ 3) (e) : d e ≤ m ^ 2 := by
  obtain ⟨i,j⟩ := e
  rw [Fintype.sum_prod_type] at hd
  have hr : rowDegree d i < q := lt_of_le_of_lt
    (single_le_sum (f := rowDegree d) (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
    (hd.trans_lt hq)
  rw [← mode_rows hm hz hq hf hne i hr]
  exact single_le_sum (f := fun l ↦ d (i,l)) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)

end
end
end Sudoku.Mesh
