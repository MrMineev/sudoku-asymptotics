module

public import Sudoku.RectangleMarked
public import Sudoku.RectanglePoisson

/-! # Independent-cell transfer for weighted observations

Only the pairing against the original degree fibre must be invariant.
The centres themselves can depend arbitrarily on the array.
-/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ}

def polynomial (f : Placement m h) (W : Weight m k) (z : Array m k)
    (c : Centre m k) : Tests m k :=
  (Fintype.card (BoxOrder m h) : ℂ)⁻¹ • (multiplicity m k h : ℂ)⁻¹ •
    ∑ π, ∑ a : Draw (permuted f π) k,
      (monomial z (Rect.profile a) * W (raw a)) • observe c (raw a)

theorem polynomial_pair (f : Placement m h) (W : Weight m k) (z : Array m k)
    (c : Centre m k) (d : Fin k → Fin (m^2+1)) :
    pair f W d (polynomial f W z c) = pair f W d (polynomial f W z 0) := by
  simp only [polynomial,map_sum,map_smul,centre_free]

theorem polynomial_shift (hh : h < m) (hk : k < m) (f : Placement m h) (W : Weight m k)
    (z : Array m k) (l : Line m k) (u : ℂ) (c : Centre m k) :
    polynomial f W (shift l u z) c = u ^ deg (target m k h) l • polynomial f W z c := by
  have he (π : BoxOrder m h) (a : Draw (permuted f π) k) :
      deg (Rect.profile a) l = deg (target m k h) l := congrFun (profile_margins hh hk a) l
  simp only [polynomial,monomial_shift,he,smul_sum,smul_smul]
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro a _
  congr 1
  ring

def normalized (f : Placement m h) (W : Weight m k) (c : Array m k → Centre m k)
    (z : Array m k) := (psi h z)⁻¹ • polynomial f W z (c z)

theorem normalized_invariant (hh : h < m) (hk : k < m) (f : Placement m h)
    (W : Weight m k) (c : Array m k → Centre m k) (d : Fin k → Fin (m^2+1)) :
    Invariant (fun z ↦ pair f W d (normalized f W c z)) := by
  intro l u hu z
  simp only [normalized,psi_shift,map_smul,polynomial_pair,smul_eq_mul]
  rw [polynomial_shift hh hk,map_smul,smul_eq_mul,← div_eq_inv_mul,← div_eq_inv_mul,
    mul_comm (u ^ _),mul_div_mul_right _ _ (pow_ne_zero _ hu)]

def mesh (ζ : ℂ) (q : ℕ) (F : Array m k → Tests m k) :=
  ((q:ℂ)^Fintype.card (Index m k))⁻¹ • ∑ w : Index m k → Fin q, F (phase ζ w)

theorem pair_mesh (ζ : ℂ) (q : ℕ) (f : Placement m h) (W : Weight m k)
    (d : Fin k → Fin (m^2+1)) (F : Array m k → Tests m k) :
    pair f W d (mesh ζ q F) = mass ζ q (fun z ↦ pair f W d (F z)) := by
  simp only [mesh,mass,map_smul,map_sum,div_eq_inv_mul,smul_eq_mul]

def rawPhase (f : Placement m h) (W : Weight m k) (c : Array m k → Centre m k)
    (z : Array m k) := (monomial z (target m k h))⁻¹ • polynomial f W z (c z)

theorem transform_eq (hh : h < m) (hk : k < m) (ζ : ℂ) (q : ℕ) (f : Placement m h)
    (W : Weight m k) (c : Array m k → Centre m k) :
    transform f W ζ (fun w : Index m k → Fin q ↦ c (phase ζ w)) =
      (prob m k h : ℂ)⁻¹ • mesh ζ q (rawPhase f W c) := by
  have hu : (U m k h : ℂ) = (multiplicity m k h : ℂ) * prob m k h := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_natCast] using
      congrArg Complex.ofReal (U_prob hh.le hk)
  simp only [transform,mesh,rawPhase,polynomial,atPhase,hu,mul_inv,smul_sum,smul_smul,
    div_eq_inv_mul]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro a _
  congr 1
  ring

theorem poisson_split (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m)
    (hz : IsPrimitiveRoot ζ q) (hq : m^5 < q) (hh : h < m) (hk : k+1 < m)
    (f : Placement m h) {F : Array m k → ℂ} (hi : Invariant (fun z ↦ F z / psi h z)) :
    mass ζ q (fun z ↦ F z / monomial z (target m k h)) =
      (comparison m k h : ℂ) *
        poisson ζ q h ((region m k).indicator (fun z ↦ F z / psi h z)) +
      mass ζ q ((region m k)ᶜ.indicator (fun z ↦ F z / monomial z (target m k h))) := by
  have ht : Invariant ((region m k).indicator (fun z ↦ F z / psi h z)) := by
    intro l u hu z
    simp only [Set.indicator,region_stable m k l u hu z,hi l u hu z]
  have hq' := (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 3 ≤ 5)).trans_lt hq
  rw [poisson_eq hz hq hh hk ht,projection hz hq' hh (by omega) ht,mass,mass,mass,
    ← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  apply congrArg (· / _)
  apply sum_congr rfl
  intro w _
  by_cases he : phase ζ w ∈ region m k
  · rw [Set.indicator_of_mem he,Set.indicator_of_notMem (show phase ζ w ∉ (region m k)ᶜ from
      fun h ↦ h he),add_zero]
    have hs := (region_nonzero hm hg hh (by omega) f he).2
    generalize phase ζ w = z at *
    rw [show (comparison m k h : ℂ) * (F z / psi h z *
          (tablePoly h z / monomial z (target m k h))) =
        (F z / psi h z * psi h z) / monomial z (target m k h) from by
          unfold psi; ring,div_mul_cancel₀ _ hs]
  rw [Set.indicator_of_notMem he,Set.indicator_of_mem (show phase ζ w ∈ (region m k)ᶜ from he),
    zero_mul,mul_zero,zero_add]

def poissonPart (ζ : ℂ) (q : ℕ) (f : Placement m h) (W : Weight m k)
    (c : Array m k → Centre m k) :=
  mesh ζ q fun z ↦ (∏ e, Mesh.poissonWeight (target m k h e) (z e)) •
    (region m k).indicator (normalized f W c) z

def outerPart (ζ : ℂ) (q : ℕ) (f : Placement m h) (W : Weight m k)
    (c : Array m k → Centre m k) :=
  mesh ζ q ((region m k)ᶜ.indicator (rawPhase f W c))

def splitFrame (ζ : ℂ) (q : ℕ) (f : Placement m h) (W : Weight m k)
    (c : Array m k → Centre m k) :=
  (prob m k h : ℂ)⁻¹ •
    ((comparison m k h : ℂ) • poissonPart ζ q f W c + outerPart ζ q f W c)

theorem pair_split (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m)
    (hz : IsPrimitiveRoot ζ q) (hq : m^5 < q) (hh : h < m) (hk : k+1 < m)
    (f : Placement m h) (W : Weight m k) (c : Array m k → Centre m k)
    (d : Fin k → Fin (m^2+1)) :
    pair f W d (splitFrame ζ q f W c) = pair f W d (fun p x ↦ ↑(measured f W p x)) := by
  have hq' := (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 2 ≤ 5)).trans_lt hq
  rw [← pair_transform hz hq' f W (fun w ↦ c (phase ζ w)),transform_eq hh (by omega),
    splitFrame,map_smul,map_smul]
  let F (z : Array m k) := pair f W d (polynomial f W z (c z))
  have hi : Invariant (fun z ↦ F z / psi h z) := by
    simpa only [normalized,map_smul,smul_eq_mul,← div_eq_inv_mul,F] using
      normalized_invariant hh (by omega) f W c d
  apply congrArg ((prob m k h : ℂ)⁻¹ • ·)
  have he (S : Set (Array m k)) (g : Array m k → Tests m k) (z : Array m k) :
      pair f W d (S.indicator g z) = S.indicator (fun z ↦ pair f W d (g z)) z := by
    by_cases h : z ∈ S <;> simp [h]
  simp only [poissonPart,outerPart,map_add,map_smul,pair_mesh,he,smul_eq_mul,
    normalized,rawPhase,← div_eq_inv_mul]
  have hc (z : Array m k) (a : ℂ) :
      (∏ e, Mesh.poissonWeight (target m k h e) (z e)) * a =
        a * ∏ e, Mesh.poissonWeight (target m k h e) (z e) := mul_comm _ _
  simpa only [poisson,hc,F] using (poisson_split hm hg hz hq hh hk f hi).symm

theorem insertion_bound (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m)
    (hz : IsPrimitiveRoot ζ q) (hq : m^5 < q) (hh : h < m) (hk : k+1 < m)
    (f : Placement m h) (W : Weight m k) (c : Array m k → Centre m k)
    (P : Finset (Marks m k)) (hP : ∀ p ∈ P, ∀ r, degree r = degree p → r ∈ P) :
    ∑ p ∈ P, Network.rms (measured f W p)^2 ≤
      ∑ p ∈ P, massSq (splitFrame ζ q f W c) p := by
  have hd (p) (hp : p ∈ P) : degree p ∈ P.image degree := mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hd,← sum_fiberwise_of_maps_to hd (massSq _)]
  apply sum_le_sum
  intro d h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  have he : P.filter (fun r ↦ degree r = degree p) = fibre (degree p) := by
    ext r
    simp [fibre_eq,and_iff_right_of_imp (hP p hp r)]
  rw [he]
  exact degree_bound f W _ _ (pair_split hm hg hz hq hh hk f W c _)

end
end
end Sudoku.Rect.Stack
