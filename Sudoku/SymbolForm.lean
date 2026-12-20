module

public import Sudoku.TraceBound
public import Sudoku.SymbolRank
import Mathlib.Tactic.FieldSimp

/-! # Trace saving for centred invariant matrices on balanced words -/

namespace Sudoku.SymbolAction
@[expose] public section
open Matrix Module Module.End Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

structure Invariant (A : Matrix (X m) (X m) ℝ) : Prop where
  symbols : ∀ σ x y, A (act σ x) (act σ y) = A x y
  rows : ∀ y, Anonymous (fun x ↦ A x y)
  centred : ∀ x, ∑ y, A x y = 0

variable {A : Matrix (X m) (X m) ℝ}

theorem Invariant.stable (h : Invariant A) (r : ℝ) :
    Stable (eigenspace (toLin' A) r) := by
  intro f hf σ
  rw [mem_eigenspace_iff,toLin'_apply] at hf ⊢
  funext x
  change _ = (r • f) (act σ x)
  rw [← hf]
  exact Fintype.sum_equiv (act σ) _ _ fun y ↦ by simp only [Function.comp_apply,h.symbols]

theorem Invariant.rank (h : Invariant A) {r : ℝ} (hr : r ≠ 0)
    {v : X m → ℝ} (hv : v ≠ 0) (he : A *ᵥ v = r • v) (hm : 8 ≤ m) :
    (m:ℝ)^4 / 256 ≤ finrank ℝ (eigenspace (toLin' A) r) := by
  have ha : Anonymous v := by
    intro π x
    apply mul_left_cancel₀ hr
    change (r • v) _ = (r • v) _
    rw [← he]
    exact sum_congr rfl fun y _ ↦ congrArg (· * v y) (h.rows y π x)
  have hn : ∃ x y, v x ≠ v y := by
    by_contra! hc
    apply hv
    funext x
    apply mul_left_cancel₀ hr
    change (r • v) x = r * 0
    rw [← he,mul_zero,mulVec,dotProduct]
    calc
      _ = ∑ y, A x y * v x := sum_congr rfl fun y _ ↦ congrArg (_ * ·) (hc y x)
      _ = 0 := by rw [← sum_mul,h.centred,zero_mul]
  obtain ⟨x,y,hxy⟩ := hn
  let n := m^2 / 4
  have hm' : 2*m+8 ≤ m^2 := by nlinarith
  have hb : m^2 ≤ 8*(n-1) := by unfold n; omega
  have hrank := rank_bound (h.stable r) (mem_eigenspace_iff.mpr he) ha hxy
    (n := n) (by unfold n; omega)
  have hk : m^4 ≤ 256 * n.choose 2 := by
    have hu : m^2 ≤ 8*n := by omega
    have hh : m^4 ≤ 64 * (n*(n-1)) := by
      convert Nat.mul_le_mul hu hb using 1 <;> ring
    rw [Nat.choose_two_right]
    have : 2 ≤ n*(n-1) := Nat.le_trans (by decide : 2 ≤ 2*1)
      (Nat.mul_le_mul (by omega) (by omega))
    omega
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 256),mul_comm _ (256:ℝ)]
  exact_mod_cast hk.trans (Nat.mul_le_mul_left _ hrank)

theorem Invariant.form (h : Invariant A) (hp : A.PosSemidef) (hm : 8 ≤ m)
    (u : X m → ℝ) :
    u ⬝ᵥ (A *ᵥ u) ≤ ((4:ℝ)/m)^4 * A.trace * (u ⬝ᵥ u) := by
  have hh := trace_form hp (k := (m:ℝ)^4 / 256)
    (fun _ hr _ hv he ↦ h.rank hr.ne' hv he hm) u
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  field_simp at hh ⊢
  linarith

end
end
end Sudoku.SymbolAction
