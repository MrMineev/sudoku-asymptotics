module

public import Sudoku.MaskRate

/-! # The Fourier triangle inequality for an arbitrary group of mask levels -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m q : ℕ}

def joint (P : Finset (Mask m)) (f : Output m) := √(∑ p ∈ P, outputEnergy f p)

theorem joint_square (P : Finset (Mask m)) (f : Output m) :
    joint P f ^ 2 = ∑ p ∈ P, outputEnergy f p :=
  sq_sqrt (sum_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _)

theorem joint_eq (P : Finset (Mask m)) (f : Output m) :
    joint P f = √((Fintype.card (Labels m) : ℝ)⁻¹) *
      √(∑ j ∈ P ×ˢ (univ : Finset (Labels m)), ‖f j.1 j.2‖^2) := by
  simp only [joint,outputEnergy,expect_univ,NNRat.smul_def,NNRat.cast_inv,
    NNRat.cast_natCast,← mul_sum,sum_product,sqrt_mul (by positivity : 0 ≤
      (Fintype.card (Labels m) : ℝ)⁻¹)]

theorem joint_add (P : Finset (Mask m)) (f g : Output m) :
    joint P (f+g) ≤ joint P f + joint P g := by
  rw [joint_eq,joint_eq,joint_eq,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  let J := P ×ˢ (univ : Finset (Labels m))
  apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  apply le_trans (b := ∑ j ∈ J, (‖f j.1 j.2‖ + ‖g j.1 j.2‖)^2)
  · exact sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum,sq_sqrt
    (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_mul_le_sqrt_mul_sqrt J _ _) (by norm_num))) le_rfl

theorem joint_sum {α : Type} (P : Finset (Mask m)) (S : Finset α) (f : α → Output m) :
    joint P (∑ i ∈ S, f i) ≤ ∑ i ∈ S, joint P (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [joint,outputEnergy]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (joint_add _ _ _).trans (add_le_add le_rfl ih)

theorem joint_smul (P : Finset (Mask m)) (a : ℂ) (f : Output m) :
    joint P (a • f) = ‖a‖ * joint P f := by
  simp only [joint_eq,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← mul_sum,
    sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)]
  ring

def piece (ζ : ℂ) (c : Frequencies m q → Centres m) (S : Finset (Frequencies m q)) : Output m :=
  (skeletonCount m : ℂ)⁻¹ • ((q : ℂ) ^ (m^2))⁻¹ •
    ∑ k ∈ S, atFrequency (phase ζ k) (c k)

theorem piece_le (P : Finset (Mask m)) (ζ : ℂ) (c : Frequencies m q → Centres m)
    (S : Finset (Frequencies m q)) :
    joint P (piece ζ c S) ≤
      (∑ k ∈ S, joint P (atFrequency (phase ζ k) (c k))) / (q : ℝ)^(m^2) / skeletonCount m := by
  rw [piece,joint_smul,joint_smul,norm_inv,norm_inv,norm_pow,Complex.norm_natCast,
    Complex.norm_natCast,div_eq_inv_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (joint_sum _ _ _) (by positivity))
    (by positivity)

def interval (m L U : ℕ) := univ.filter fun p : Mask m ↦ markCount p ∈ Ico L U

theorem joint_interval (L U : ℕ) (f : Output m) :
    joint (interval m L U) f ^ 2 = ∑ A ∈ Ico L U, ∑ p ∈ level m A, outputEnergy f p := by
  rw [joint_square]
  have he (p) (hp : p ∈ interval m L U) := (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to he]
  apply sum_congr rfl
  intro A hA
  have hh : (interval m L U).filter (fun p ↦ markCount p = A) = level m A := by
    rw [interval,level,filter_filter]
    apply filter_congr
    intro p _
    exact and_iff_right_of_imp fun e ↦ by rw [e]; exact hA
  rw [hh]

theorem marked_interval (L U : ℕ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q)
    (c : Frequencies m q → Centres m) (S : Finset (Frequencies m q)) :
    √(∑ p ∈ interval m L U, markedEnergy p) ≤
      joint (interval m L U) (piece ζ c S) + joint (interval m L U) (piece ζ c Sᶜ) := by
  have he : piece ζ c S + piece ζ c Sᶜ = frameFourier ζ c := by
    rw [piece,piece,← smul_add,← smul_add,sum_add_sum_compl]
    rfl
  apply le_trans _ (joint_add _ _ _)
  rw [he,joint]
  apply sqrt_le_sqrt
  let D := univ.filter fun d : Degree m ↦ (∑ i, (d i).val) ∈ Ico L U
  have hd (p) (hp : p ∈ interval m L U) : degrees p ∈ D :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
  rw [← sum_fiberwise_of_maps_to hd,← sum_fiberwise_of_maps_to hd (outputEnergy _)]
  apply sum_le_sum
  intro d hd'
  have hh : (interval m L U).filter (fun p ↦ degrees p = d) = masks d := by
    rw [masks_eq,interval,filter_filter]
    apply filter_congr
    intro p _
    exact and_iff_right_of_imp fun h ↦ by subst d; exact (mem_filter.mp hd').2
  rw [hh]
  exact degree_fourier_bound hz hq c d

end
end
end Sudoku.Network.Masking
