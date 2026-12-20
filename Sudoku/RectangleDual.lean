module

public import Sudoku.RectangleDomination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous contraction on unions of degree fibres

The dual vector is the balanced observation itself. Only its scalar pairing
must be holomorphic; the pointwise choice of centres need not be continuous.
-/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ} {ζ : ℂ} {P : Finset (Marks m k)} {C B : ℝ}

def ClosedDegrees (P : Finset (Marks m k)) :=
  ∀ p ∈ P, ∀ r, degree r = degree p → r ∈ P

def dual (f : Placement m h) (W : Weight m k) (P : Finset (Marks m k)) :
    Tests m k →ₗ[ℂ] ℂ :=
  (Fintype.card (Fin k → X m) : ℂ)⁻¹ • ∑ d ∈ P.image degree, pair f W d

def actual (f : Placement m h) (W : Weight m k) : Tests m k :=
  fun p x ↦ ↑(measured f W p x)

def size (P : Finset (Marks m k)) (F : Tests m k) :=
  √(∑ p ∈ P, massSq F p)

theorem size_sq (P : Finset (Marks m k)) (F : Tests m k) :
    size P F ^ 2 = ∑ p ∈ P, massSq F p :=
  sq_sqrt (sum_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _)

theorem actual_sq (P : Finset (Marks m k)) (f : Placement m h) (W : Weight m k) :
    size P (actual f W) ^ 2 = ∑ p ∈ P, rms (measured f W p)^2 := by
  simp only [size_sq,actual,massSq,Complex.norm_real,Real.norm_eq_abs,sq_abs,rms_sq]

theorem dual_apply (hp : ClosedDegrees P) (f : Placement m h) (W : Weight m k)
    (F : Tests m k) :
    dual f W P F = (Fintype.card (Fin k → X m) : ℂ)⁻¹ *
      ∑ j ∈ P ×ˢ (univ : Finset (Fin k → X m)), actual f W j.1 j.2 * F j.1 j.2 := by
  have he (d) (hd : d ∈ P.image degree) : fibre d = P.filter (fun r ↦ degree r = d) := by
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hd
    ext r
    simp [fibre_eq,and_iff_right_of_imp (hp p hp' r)]
  simp only [dual,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,pair_apply,sum_product]
  rw [← sum_fiberwise_of_maps_to (fun p h ↦ mem_image_of_mem degree h : ∀ p ∈ P,
    degree p ∈ P.image degree) (fun p ↦ ∑ x, actual f W p x * F p x)]
  exact congrArg (_ * ·) (sum_congr rfl fun d hd ↦ by rw [he d hd]; rfl)

theorem size_product (P : Finset (Marks m k)) (F : Tests m k) :
    size P F = √((Fintype.card (Fin k → X m) : ℝ)⁻¹) *
      √(∑ j ∈ P ×ˢ (univ : Finset (Fin k → X m)), ‖F j.1 j.2‖ ^ 2) := by
  simp only [size,massSq,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
    ← mul_sum,sum_product,sqrt_mul (by positivity : 0 ≤ (Fintype.card (Fin k → X m) : ℝ)⁻¹)]

theorem dual_le (hp : ClosedDegrees P) (f : Placement m h) (W : Weight m k)
    (F : Tests m k) : ‖dual f W P F‖ ≤ size P (actual f W) * size P F := by
  rw [dual_apply hp,norm_mul,norm_inv,Complex.norm_natCast,size_product,size_product,
    mul_mul_mul_comm,← sq,sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  exact sum_mul_le_sqrt_mul_sqrt _ _ _

theorem dual_self (hp : ClosedDegrees P) (f : Placement m h) (W : Weight m k) :
    ‖dual f W P (actual f W)‖ = size P (actual f W)^2 := by
  rw [dual_apply hp,sum_product,actual_sq]
  simp only [actual,← Complex.ofReal_pow,← Complex.ofReal_sum,← sq,norm_mul,norm_inv,
    Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,rms_sq,expect_univ,NNRat.smul_def,
    NNRat.cast_inv,NNRat.cast_natCast,← mul_sum]
  rw [abs_of_nonneg (by positivity)]

theorem dual_analytic (f : Placement m h) (W : Weight m k) (P : Finset (Marks m k))
    (c : Array m k → Centre m k) {U : Set ℂ} {Z : ℂ → Array m k}
    (hd : ∀ e, DifferentiableOn ℂ (fun a ↦ Z a e) U)
    (hn : ∀ a ∈ U, psi h (Z a) ≠ 0) :
    DifferentiableOn ℂ (fun a ↦ dual f W P (normalized f W c (Z a))) U := by
  have he (d : Index m k → ℕ) : DifferentiableOn ℂ (fun a ↦ monomial (Z a) d) U :=
    DifferentiableOn.fun_finsetProd fun e _ ↦ (hd e).pow _
  simp only [dual,LinearMap.smul_apply,LinearMap.sum_apply,normalized,map_smul,smul_eq_mul,
    polynomial_pair,← div_eq_inv_mul]
  apply DifferentiableOn.div _ _ hn
  · apply DifferentiableOn.div_const
    apply DifferentiableOn.fun_sum
    intro d _
    simp only [polynomial,map_sum,map_smul,smul_eq_mul]
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.const_mul
    exact DifferentiableOn.fun_sum fun _ _ ↦ DifferentiableOn.fun_sum fun _ _ ↦
      ((he _).mul_const _).mul_const _
  apply DifferentiableOn.const_mul
  exact DifferentiableOn.fun_sum fun _ _ ↦ (he _).const_mul _

theorem dual_controlled (hh : h < m) (hk : k < m) (hp : ClosedDegrees P)
    (f : Placement m h) (W : Weight m k) (c : Array m k → Centre m k)
    (hc : 0 ≤ C) (hd : ∀ z, Disc (64*Mesh.radius m) (Mesh.cutoff m) z →
      size P (normalized f W c z) ≤ ‖ratio f z‖ * C) :
    Controlled f (size P (actual f W) * C) (fun z ↦ dual f W P (normalized f W c z)) := by
  refine ⟨mul_nonneg (sqrt_nonneg _) hc,?_,?_,dual_analytic f W P c⟩
  · intro l u hu z
    simp only [dual,LinearMap.smul_apply,LinearMap.sum_apply,normalized_invariant hh hk f W c
      _ l u hu z]
  intro z hz
  apply (dual_le hp f W _).trans
  rw [mul_left_comm ‖ratio f z‖]
  exact mul_le_mul_of_nonneg_left (hd z hz) (sqrt_nonneg _)

theorem dual_poisson (ζ : ℂ) (q : ℕ) (f : Placement m h) (W : Weight m k)
    (P : Finset (Marks m k)) (c : Array m k → Centre m k) :
    dual f W P (poissonPart ζ q f W c) =
      poisson ζ q h ((region m k).indicator (fun z ↦ dual f W P (normalized f W c z))) := by
  simp only [poissonPart,mesh,poisson,mass,map_smul,map_sum,smul_eq_mul,div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases he : phase ζ t ∈ region m k
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem he,mul_comm]
  simp [he]

theorem dual_poisson_centres (ζ : ℂ) (q : ℕ) (f : Placement m h) (W : Weight m k)
    (P : Finset (Marks m k)) (c a : Array m k → Centre m k) :
    dual f W P (poissonPart ζ q f W c) = dual f W P (poissonPart ζ q f W a) := by
  rw [dual_poisson,dual_poisson]
  simp only [dual,LinearMap.smul_apply,LinearMap.sum_apply,normalized,
    map_smul,polynomial_pair]

theorem contraction (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m)
    (hh : h < m) (hk : k+1 < m) (hz : IsPrimitiveRoot ζ (m^6)) (hu : Dominates m k h ζ)
    (hp : ClosedDegrees P) (f : Placement m h) (W : Weight m k) (c : Array m k → Centre m k)
    (hc : 0 ≤ C) (hd : ∀ z, Disc (64*Mesh.radius m) (Mesh.cutoff m) z →
      size P (normalized f W c z) ≤ ‖ratio f z‖ * C)
    (hb : 0 ≤ B) {a : Array m k → Centre m k}
    (ho : size P (outerPart ζ (m^6) f W a) ≤ prob m k h * B) :
    ∑ p ∈ P, rms (measured f W p)^2 ≤ (26*C+B)^2 := by
  have hq : m^5 < m^6 := Nat.pow_lt_pow_right hm (by decide)
  have he : dual f W P (splitFrame ζ (m^6) f W a) = dual f W P (actual f W) := by
    simp only [dual,LinearMap.smul_apply,LinearMap.sum_apply,pair_split hm hg hz hq hh hk]
    rfl
  have ht := hu.2 _ _ _ (dual_controlled hh (by omega) hp f W c hc hd)
  rw [← dual_poisson,dual_poisson_centres _ _ _ _ _ c a] at ht
  have hr := (dual_le hp f W _).trans (mul_le_mul_of_nonneg_left ho (sqrt_nonneg _))
  have hn := hu.1
  have hs : size P (actual f W)^2 ≤ size P (actual f W) * (26*C+B) := by
    rw [← dual_self hp,← he,splitFrame,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,
      norm_mul,norm_inv,Complex.norm_of_nonneg hn.le,inv_mul_le_iff₀ hn]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_of_nonneg (comparison_pos _ _ _).le]
    exact (add_le_add ht hr).trans_eq (by ring)
  rw [← actual_sq]
  have h0 : 0 ≤ size P (actual f W) := sqrt_nonneg _
  apply (sq_le_sq₀ h0 (by positivity)).mpr
  rcases h0.eq_or_lt with he|ht
  · rw [← he]; positivity
  rw [sq] at hs
  exact (mul_le_mul_iff_right₀ ht).mp hs

end
end
end Sudoku.Rect.Stack
