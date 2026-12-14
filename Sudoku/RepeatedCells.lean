module

public import Sudoku.CoordinateJets
import Mathlib.Tactic.Ring

/-! # Only repeated cells contribute to averaged derivatives -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m n : ℕ} {J : Type} [DecidableEq J]

def multiplicityAt (t : Fin n → J) (e : J) := #{i | t i = e}
def repeated (t : Fin n → J) := ∀ e, multiplicityAt t e ≠ 1

theorem support_le (t : Fin n → J) (h : repeated t) :
    (univ.image t).card * 2 ≤ n := by
  have hh : ∑ e ∈ univ.image t, multiplicityAt t e = n := by
    have he := sum_fiberwise_of_maps_to (s := univ) (t := univ.image t)
      (g := t) (fun i _ ↦ mem_image_of_mem t (mem_univ i)) (fun _ ↦ (1:ℕ))
    simpa [multiplicityAt] using he
  calc
    _ = ∑ _e ∈ univ.image t, 2 := by simp
    _ ≤ ∑ e ∈ univ.image t, multiplicityAt t e := by
      apply sum_le_sum
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      have hp : 0 < multiplicityAt t (t i) :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      have := h (t i)
      omega
    _ = n := hh

abbrev MeshSample (m : ℕ) := Cell m → Fin (m^4)

def displacement (k : MeshSample m) (e : Cell m) := points m (k e) - 1
def likelihood (k : MeshSample m) := ∏ e, fullWeights m (k e)
def cellMoment (m n : ℕ) := moment (root m) (m^4) m n

theorem tuple_average (t : Fin n → Cell m) :
    ∑ k : MeshSample m, likelihood k * (∏ i, displacement k (t i)) =
      ∏ e, cellMoment m (multiplicityAt t e) := by
  have hm (r : ℕ) : cellMoment m r =
      ∑ j, fullWeights m j * (points m j - 1)^r := by
    rw [cellMoment,moment,cellAverage,sum_div]
    apply sum_congr rfl
    intro j _
    unfold fullWeights cellWeight points meshPoint
    ring
  simp_rw [hm]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro k _
  rw [prod_mul_distrib]
  congr 1
  rw [← prod_fiberwise univ t (fun i ↦ displacement k (t i))]
  apply prod_congr rfl
  intro e _
  rw [multiplicityAt,← prod_const]
  exact prod_congr rfl fun i hi ↦ congrArg (displacement k) (mem_filter.mp hi).2

def radialMean (f : (Cell m → ℂ) → ℂ) (a : ℂ) :=
  ∑ k : MeshSample m, likelihood k * f (a • displacement k)

def tupleWeight (t : Fin n → Cell m) := ∏ e, cellMoment m (multiplicityAt t e)

theorem mean_deriv {f : (Cell m → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (radialMean f) 0 = ∑ t : Fin n → Cell m, tupleWeight t * mixedJet f t := by
  have hd (k : MeshSample m) := ray_smooth hf (displacement k) n
  unfold radialMean
  rw [iteratedDeriv_fun_sum (fun k _ ↦ contDiffAt_const.mul (hd k))]
  simp_rw [iteratedDeriv_const_mul _ (hd _),coordinate_expansion hf,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [tupleWeight,← tuple_average,sum_mul]
  exact sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

theorem cellMoment_one (hm : 2 ≤ m) : cellMoment m 1 = 0 := by
  have hp : 0 < m := by omega
  have he : 4 ≤ m^2 := by nlinarith
  exact moment_one hp (Complex.isPrimitiveRoot_exp (m^4) (by positivity)) (by nlinarith)

theorem mean_repeated {f : (Cell m → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (hm : 2 ≤ m) (n : ℕ) :
    iteratedDeriv n (radialMean f) 0 =
      ∑ t : Fin n → Cell m with repeated t, tupleWeight t * mixedJet f t := by
  rw [mean_deriv hf]
  symm
  apply sum_subset (filter_subset _ _)
  intro t ht hn
  have hh : ¬repeated t := fun h ↦ hn (mem_filter.mpr ⟨ht,h⟩)
  obtain ⟨e,he⟩ := not_forall.mp hh
  have h₀ : tupleWeight t = 0 :=
    prod_eq_zero (mem_univ e) (by rw [not_ne_iff.mp he,cellMoment_one hm])
  rw [h₀,zero_mul]

end
end
end Sudoku.Mesh
