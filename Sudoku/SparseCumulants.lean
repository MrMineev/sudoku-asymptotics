module

public import Sudoku.LogJets
import Mathlib.Tactic.Ring

/-! # Reconstruct the radial cumulants from sparse mixed derivatives -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Filter Topology AnalyticWeights
open scoped Classical
noncomputable section

def jetProduct (u v : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ range (n+1), (n.choose i : ℂ) * u i * v (n-i)

private structure JetOf (f : ℂ → ℂ) (u : ℕ → ℂ) : Prop where
  smooth : ∀ n : ℕ, ContDiffAt ℂ n f 0
  eq : ∀ n, iteratedDeriv n f 0 = u n

namespace JetOf
variable {f g : ℂ → ℂ} {u v : ℕ → ℂ}

private theorem add (h : JetOf f u) (k : JetOf g v) :
    JetOf (fun a ↦ f a + g a) (fun n ↦ u n + v n) :=
  ⟨fun n ↦ (h.smooth n).add (k.smooth n),fun n ↦ by
    rw [iteratedDeriv_fun_add (h.smooth n) (k.smooth n),h.eq,k.eq]⟩

private theorem sub (h : JetOf f u) (k : JetOf g v) :
    JetOf (fun a ↦ f a - g a) (fun n ↦ u n - v n) :=
  ⟨fun n ↦ (h.smooth n).sub (k.smooth n),fun n ↦ by
    rw [iteratedDeriv_fun_sub (h.smooth n) (k.smooth n),h.eq,k.eq]⟩

private theorem mul (h : JetOf f u) (k : JetOf g v) :
    JetOf (fun a ↦ f a * g a) (jetProduct u v) :=
  ⟨fun n ↦ (h.smooth n).mul (k.smooth n),fun n ↦ by
    simp only [iteratedDeriv_fun_mul (h.smooth n) (k.smooth n),h.eq,k.eq,jetProduct]⟩

private theorem scale (h : JetOf f u) (c : ℂ) :
    JetOf (fun a ↦ c * f a) (fun n ↦ c * u n) :=
  ⟨fun n ↦ contDiffAt_const.mul (h.smooth n),fun n ↦ by
    rw [iteratedDeriv_const_mul c (h.smooth n),h.eq]⟩

private theorem divide (h : JetOf f u) (c : ℂ) :
    JetOf (fun a ↦ f a / c) (fun n ↦ u n / c) :=
  ⟨fun n ↦ (h.smooth n).div_const c,fun n ↦ by rw [iteratedDeriv_div_const,h.eq]⟩

end JetOf

def jetCumulants (u v w : ℕ → ℂ) (n : ℕ) :=
  u n + (v n - jetProduct u u n)/2 +
    (w n - 3 * jetProduct u v n + 2 * jetProduct (jetProduct u u) u n)/6

def sparseCoeff (m n : ℕ) :=
  jetCumulants (sparseJet m 1) (sparseJet m 2) (sparseJet m 3) n / n.factorial

theorem fullRadial_sparse {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    coeffAtZero (fullRadial m) n = sparseCoeff m n := by
  have h (r : ℕ) : JetOf (rawMoment m r) (sparseJet m r) :=
    ⟨rawMoment_smooth (by omega) r, rawMoment_deriv hm r⟩
  have h₂ := (h 1).mul (h 1)
  have hj := ((h 1).add (((h 2).sub h₂).divide 2)).add
    ((((h 3).sub (((h 1).mul (h 2)).scale 3)).add ((h₂.mul (h 1)).scale 2)).divide 6)
  rw [coeffAtZero,sparseCoeff,← show _ = jetCumulants (sparseJet m 1) (sparseJet m 2)
    (sparseJet m 3) n from hj.eq n]
  congr 2
  funext a
  rw [fullRadial_moments,cumulants,second,third]
  ring

theorem sparseJet_zero {m r : ℕ} (hm : 2 ≤ m) (hr : r ≠ 0) : sparseJet m r 0 = 0 := by
  rw [← rawMoment_deriv hm,iteratedDeriv_zero]
  simp [rawMoment,radialMean,logPower,logRatio_one,zero_pow hr]

theorem sparseJet_one (m r : ℕ) : sparseJet m r 1 = 0 := by
  apply sum_eq_zero
  intro t ht
  have h := support_le t (mem_filter.mp ht).2
  have hp := card_pos.mpr (show (univ.image t).Nonempty from
    ⟨t 0,mem_image_of_mem _ (mem_univ _)⟩)
  omega

theorem sparse_low {m : ℕ} (hm : 2 ≤ m) :
    sparseCoeff m 0 = 0 ∧ sparseCoeff m 1 = 0 := by
  simp [sparseCoeff,jetCumulants,jetProduct,sum_range_succ,sparseJet_one,
    sparseJet_zero hm (by decide : 1 ≠ 0),sparseJet_zero hm (by decide : 2 ≠ 0),
    sparseJet_zero hm (by decide : 3 ≠ 0)]

def SparseEstimate : Prop := Tendsto (fun m : ℕ ↦ (m:ℂ) *
    ((∑ n ∈ Ico 2 7, sparseCoeff m n) - Sudoku.exponent m)) atTop (𝓝 0)

theorem full_iff_sparse : FullEstimate ↔ SparseEstimate := by
  unfold FullEstimate SparseEstimate
  apply tendsto_congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  simp only [fullSixth,fullRadial_sparse hm,sum_Ico_eq_sub _ (by decide : 2 ≤ 7)]
  rw [sum_range_succ _ 1,sum_range_one,(sparse_low hm).1,(sparse_low hm).2,add_zero,sub_zero]

theorem statement_of_sparse (hc : SparseEstimate) (hg : GraphEstimate) :
    SudokuTarget.Statement := statement_of_full (full_iff_sparse.mpr hc) hg

end
end
end Sudoku.Mesh
