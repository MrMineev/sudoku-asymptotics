module

public import Sudoku.ProfileCost

/-! # A common basis for the mean squared letter transformations -/

namespace Sudoku.Compression
@[expose] public section
open Matrix Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {γ : ℝ}

def lengthSq {ι : Type} [Fintype ι] (z : ι → ℂ) := ∑ i, ‖z i‖^2

theorem gram_form (M : LetterMap m) (z : Fin m → ℂ) :
    lengthSq (M *ᵥ z) = (star z ⬝ᵥ ((star M * M) *ᵥ z)).re := by
  have he : star (M *ᵥ z) ⬝ᵥ (M *ᵥ z) = star z ⬝ᵥ ((star M * M) *ᵥ z) := by
    rw [← mulVec_mulVec,dotProduct_mulVec (star z),star_mulVec,star_eq_conjTranspose]
  rw [← he]
  simp [lengthSq,dotProduct,Complex.conj_mul',← Complex.ofReal_pow]

theorem length_unitary {U : LetterMap m} (hu : U ∈ unitaryGroup _ ℂ) (z : Fin m → ℂ) :
    lengthSq (U *ᵥ z) = lengthSq z := by
  rw [gram_form,Unitary.star_mul_self_of_mem hu,one_mulVec]
  simpa using (gram_form (1 : LetterMap m) z).symm

structure Thin (γ : ℝ) (A : LetterMap m) : Prop where
  pos : ∀ z, lengthSq z = 1 → 0 < lengthSq (A *ᵥ z)
  contract : ∀ z, lengthSq z = 1 → lengthSq (A *ᵥ z) ≤ 1
  trace : (Matrix.trace (star A * A)).re ≤ m * γ^2

theorem gram_diagonal (A : Fin m → LetterMap m) :
    ∃ U ∈ unitaryGroup (Fin m) ℂ, ∃ d : Fin m → ℝ,
      (∑ j, d j) = ∑ i, (Matrix.trace (star (A i) * A i)).re ∧
      ∀ z, ∑ i, lengthSq ((A i * U) *ᵥ z) = ∑ j, d j * ‖z j‖^2 := by
  let G := ∑ i, star (A i) * A i
  have hs : IsHermitian G := by
    change star G = G
    simp [G,star_sum]
  let U : LetterMap m := hs.eigenvectorUnitary
  have hu : U ∈ unitaryGroup _ ℂ := hs.eigenvectorUnitary.property
  let d := hs.eigenvalues
  refine ⟨U,hu,d,?_,?_⟩
  · have he := congrArg Complex.re hs.trace_eq_sum_eigenvalues
    rw [show G.trace = _ from trace_sum _ _,Complex.re_sum,Complex.re_sum] at he
    simpa [d] using he.symm
  have hd : star U * (G * U) = diagonal (fun i ↦ (d i : ℂ)) := by
    have he : G = U * diagonal (fun i ↦ (d i : ℂ)) * star U := by
      have h := hs.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply,RCLike.ofReal_eq_complex_ofReal] at h
      exact h
    rw [he,mul_assoc _ (star U),Unitary.star_mul_self_of_mem hu,mul_one,← mul_assoc,
      Unitary.star_mul_self_of_mem hu,one_mul]
  intro z
  simp only [gram_form,star_mul,← Complex.re_sum,← dotProduct_sum,← sum_mulVec,
    mul_assoc,← Finset.mul_sum]
  simp only [← mul_assoc (star (A _)),← Finset.sum_mul]
  rw [hd,dotProduct,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [mulVec_diagonal,mul_left_comm,Pi.star_apply,Complex.star_def,Complex.conj_mul',
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

structure JointThin (γ : ℝ) (A : Fin m → LetterMap m) : Prop where
  pos : ∀ z, lengthSq z = 1 → 0 < ∑ i, lengthSq (A i *ᵥ z)
  contract : ∀ i z, lengthSq z = 1 → lengthSq (A i *ᵥ z) ≤ 1
  trace : ∀ i, (Matrix.trace (star (A i) * A i)).re ≤ m * γ^2

theorem joint_of_thin (hm : 0 < m) {A : Fin m → LetterMap m} (h : ∀ i, Thin γ (A i)) :
    JointThin γ A := by
  have : NeZero m := ⟨hm.ne'⟩
  exact ⟨fun z hz ↦ sum_pos (fun i _ ↦ (h i).pos z hz) univ_nonempty,
    fun i ↦ (h i).contract,fun i ↦ (h i).trace⟩

theorem joint_diagonal (hm : 0 < m) (hc : 0 ≤ γ)
    {A : Fin m → LetterMap m} (h : JointThin γ A) :
    ∃ U ∈ unitaryGroup (Fin m) ℂ, ∃ t : Fin m → ℝ,
      (∀ i, 0 < t i) ∧ (∀ i, t i ≤ 1) ∧ (∑ i, t i) ≤ m * γ ∧
      ∀ z, ∑ i, lengthSq ((A i * U) *ᵥ z) = m * ∑ j, (t j * ‖z j‖)^2 := by
  obtain ⟨U,hu,d,hd,he⟩ := gram_diagonal A
  have hb (j) : 0 < d j ∧ d j ≤ m := by
    let z : Fin m → ℂ := Pi.single j 1
    have hz : lengthSq (U *ᵥ z) = 1 := by
      rw [length_unitary hu]
      simp [lengthSq,z,Pi.single_apply,apply_ite norm]
    have hj : ∑ i, lengthSq (A i *ᵥ (U *ᵥ z)) = d j := by
      simp only [mulVec_mulVec,he]
      simp [z,Pi.single_apply,apply_ite norm]
    rw [← hj]
    refine ⟨h.pos _ hz,?_⟩
    simpa using sum_le_sum (s := univ) fun i _ ↦ h.contract i _ hz
  let t := fun j ↦ √(d j / m)
  have ht (j) : t j ^ 2 = d j / m := sq_sqrt (div_nonneg (hb j).1.le (by positivity))
  refine ⟨U,hu,t,fun i ↦ sqrt_pos.mpr (div_pos (hb i).1 (by positivity)),?_,?_,?_⟩
  · intro i
    exact sqrt_le_one.mpr ((div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr
      (by simpa using (hb i).2))
  · have hh : (∑ j, d j) ≤ m * (m * γ^2) := by
      rw [hd]
      simpa using sum_le_sum (s := univ) fun i _ ↦ h.trace i
    have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1:ℝ)) t
    simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      ht,← sum_div] at hs
    rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at hs
    apply le_of_sq_le_sq _ (by positivity)
    exact (hs.trans hh).trans_eq (by ring)
  intro z
  rw [he,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_pow,ht,← mul_assoc,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]

theorem thin_diagonal (hm : 0 < m) (hc : 0 ≤ γ)
    {A : Fin m → LetterMap m} (h : ∀ i, Thin γ (A i)) :
    ∃ U ∈ unitaryGroup (Fin m) ℂ, ∃ t : Fin m → ℝ,
      (∀ i, 0 < t i) ∧ (∀ i, t i ≤ 1) ∧ (∑ i, t i) ≤ m * γ ∧
      ∀ z, ∑ i, lengthSq ((A i * U) *ᵥ z) = m * ∑ j, (t j * ‖z j‖)^2 :=
  joint_diagonal hm hc (joint_of_thin hm h)

end
end
end Sudoku.Compression
