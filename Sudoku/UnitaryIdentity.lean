module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.LinearCombination

/-! # Polynomial identities on the unitary group

First continue the diagonal phases in a fixed eigenbasis, then continue
real lines in the Hermitian matrices to complex lines.
-/

namespace Sudoku.Compression
@[expose] public section
open Matrix Complex MvPolynomial
noncomputable section
variable {ι σ : Type} [Fintype ι] [DecidableEq ι]

theorem circle_infinite : {z : ℂ | ‖z‖ = 1}.Infinite := by
  let f := fun x : ℝ ↦ ((x : ℂ) + I) / (x - I)
  have hn (x : ℝ) : (x:ℂ) - I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im (sub_eq_zero.mp h)
  have hi : Function.Injective f := by
    intro x y h
    have he := (div_eq_div_iff (hn x) (hn y)).mp h
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ (show (2:ℂ) * I ≠ 0 by simp)
    linear_combination -he
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨x,rfl⟩
  change ‖((x:ℂ) + I) / (x - I)‖ = 1
  rw [norm_div,← norm_conj ((x:ℂ) + I),map_add,conj_ofReal,conj_I,← sub_eq_add_neg,
    div_self (norm_ne_zero_iff.mpr (hn x))]

theorem phase_unitary (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    diagonal z ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,diagonal_conjTranspose,
    diagonal_mul_diagonal]
  convert diagonal_one (n := ι) (α := ℂ) using 2
  funext i
  simp [Complex.mul_conj',hz]

abbrev Poly (ι : Type) := MvPolynomial (ι × ι) ℂ

def value (p : Poly ι) (A : Matrix ι ι ℂ) := eval (fun e ↦ A e.1 e.2) p

omit [Fintype ι] [DecidableEq ι] in
theorem continue_poly (p : Poly ι) (q : ι → ι → MvPolynomial σ ℂ)
    (s : σ → Set ℂ) (hs : ∀ i, (s i).Infinite)
    (h : ∀ z ∈ Set.univ.pi s, value p (.of fun i j ↦ eval z (q i j)) = 0)
    (z : σ → ℂ) : value p (.of fun i j ↦ eval z (q i j)) = 0 := by
  let f := eval₂Hom C (fun e : ι × ι ↦ q e.1 e.2)
  have he (x : σ → ℂ) : eval (fun e : ι × ι ↦ eval x (q e.1 e.2)) = (eval x).comp f := by
    apply ringHom_ext <;> simp [f]
  have hp : f p = 0 := by
    apply funext_set s hs
    intro x hx
    rw [map_zero,← RingHom.comp_apply,← he]
    exact h x hx
  change eval (fun e : ι × ι ↦ eval z (q e.1 e.2)) p = 0
  rw [he,RingHom.comp_apply,hp,map_zero]

theorem hermitian_identity (p : Poly ι)
    (h : ∀ A ∈ unitaryGroup ι ℂ, value p A = 0)
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian) : value p A = 0 := by
  let U := ha.eigenvectorUnitary.val
  let q := fun i j ↦ ∑ k, C (U i k) * X k * C (star U k j)
  have he (z : ι → ℂ) : Matrix.of (fun i j ↦ eval z (q i j)) =
      U * diagonal z * star U := by
    ext i j
    rw [Matrix.mul_apply]
    simp [q,mul_diagonal]
  rw [ha.spectral_theorem,Unitary.conjStarAlgAut_apply,← he]
  apply continue_poly p q (fun _ ↦ {z : ℂ | ‖z‖ = 1}) (fun _ ↦ circle_infinite)
  intro z hz
  rw [he]
  have hu : U ∈ unitaryGroup ι ℂ := ha.eigenvectorUnitary.property
  have hv : star U ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff,star_star]
    exact Unitary.star_mul_self_of_mem hu
  exact h _ (mul_mem (mul_mem hu (phase_unitary z fun i ↦ hz i (Set.mem_univ _))) hv)

theorem unitary_identity (p : Poly ι)
    (h : ∀ A ∈ unitaryGroup ι ℂ, value p A = 0)
    (A : Matrix ι ι ℂ) : value p A = 0 := by
  let B := (2:ℂ)⁻¹ • (A + Aᴴ)
  let D := (I/2) • (Aᴴ - A)
  have hb : B.IsHermitian := by
    simp [B,IsHermitian,add_comm]
  have hd : D.IsHermitian := by
    simp [D,IsHermitian,neg_div,neg_smul,← smul_neg]
  have ha : A = B + I • D := by
    ext i j
    simp only [B,D,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
    linear_combination (Aᴴ i j - A i j) * (-1/2) * I_sq
  let q := fun i j ↦ C (B i j) + X () * C (D i j)
  have he (z : Unit → ℂ) : Matrix.of (fun i j ↦ eval z (q i j)) = B + z () • D := by
    ext i j
    simp [q]
  rw [ha,← he (fun _ ↦ I)]
  apply continue_poly p q (fun _ ↦ Set.range Complex.ofReal)
    (fun _ ↦ Set.infinite_range_of_injective Complex.ofReal_injective)
  intro z hz
  obtain ⟨x,hx⟩ := hz () (Set.mem_univ _)
  rw [he,← hx]
  exact hermitian_identity p h (hb.add (hd.smul (by simp [IsSelfAdjoint])))

end
end
end Sudoku.Compression
