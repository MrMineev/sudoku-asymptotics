module

public import Sudoku.FullRadial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Expanding a radial derivative in ordered coordinate tuples -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] {f : (J → ℂ) → ℂ}

def mixedJet (f : (J → ℂ) → ℂ) {n : ℕ} (t : Fin n → J) :=
  iteratedFDeriv ℂ n f 0 (fun i ↦ Pi.single (t i) 1)

theorem ray_deriv (hf : AnalyticAt ℂ f 0) (v : J → ℂ) (n : ℕ) :
    iteratedDeriv n (fun a : ℂ ↦ f (a • v)) 0 =
      iteratedFDeriv ℂ n f 0 (fun _ ↦ v) := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  obtain ⟨s,hs,ho,hz⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
  have ha : AnalyticOnNhd ℂ f s := fun _ h ↦ hs h
  have hx : L 0 ∈ s := by rwa [map_zero]
  have hu := ho.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (ha.contDiffOn ho.uniqueDiffOn)
    ho.uniqueDiffOn hu.uniqueDiffOn hx (le_refl (n : WithTop ℕ∞))
  rw [iteratedFDerivWithin_of_isOpen n hu (show (0:ℂ) ∈ L ⁻¹' s from hx),
    iteratedFDerivWithin_of_isOpen n ho hx,map_zero] at he
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℂ n (f ∘ L) 0 _ = _
  rw [he]
  simp [L]

theorem coordinate_expansion (hf : AnalyticAt ℂ f 0) (v : J → ℂ) (n : ℕ) :
    iteratedDeriv n (fun a : ℂ ↦ f (a • v)) 0 =
      ∑ t : Fin n → J, (∏ i, v (t i)) * mixedJet f t := by
  let D := iteratedFDeriv ℂ n f 0
  have hv : (fun _ : Fin n ↦ v) = fun _ ↦ ∑ j, v j • (Pi.single j 1 : J → ℂ) := by
    funext i j
    simp [Pi.single_apply]
  rw [ray_deriv hf,hv,D.map_sum (fun (_ : Fin n) j ↦ v j • (Pi.single j 1 : J → ℂ))]
  apply sum_congr rfl
  intro t _
  exact D.map_smul_univ (fun i ↦ v (t i)) (fun i ↦ Pi.single (t i) 1)

theorem ray_smooth (hf : AnalyticAt ℂ f 0) (v : J → ℂ) (n : ℕ) :
    ContDiffAt ℂ n (fun a : ℂ ↦ f (a • v)) 0 := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have ha : AnalyticAt ℂ f (L 0) := by rwa [map_zero]
  exact (ha.comp (L.analyticAt 0)).contDiffAt

end
end
end Sudoku.Mesh
