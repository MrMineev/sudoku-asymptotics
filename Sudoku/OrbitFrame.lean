module

public import Sudoku.CyclicTrace

/-! # Domination by rotated sparse projections -/

namespace Sudoku.Compression
@[expose] public section
open Matrix Finset Module Filter Real Network.Letters
open scoped Classical
noncomputable section
variable {m r s : ℕ} {A : WordMap m} {a : ℝ}

theorem low_orthogonal (hr : r ≤ m) (ha : A ∈ averages (cut m r s)) (hi : Invariant A)
    {x : Vec m} (he : A *ᵥ x = (a:ℂ) • x) (hl : ¬1 ≤ (cost m r s : ℝ) * a)
    {v : Vec m} (hv : v ∈ orbit m r s) : star x ⬝ᵥ v = 0 := by
  induction hv using Submodule.span_induction with
  | zero => exact dotProduct_zero _
  | add _ _ _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
  | smul _ _ _ hx => rw [dotProduct_smul,hx,smul_zero]
  | mem _ h =>
    obtain ⟨U,hu,y,hy,rfl⟩ := h
    let B := tensor U * cut m r s
    have he' : A *ᵥ (star B *ᵥ x) = (a:ℂ) • (star B *ᵥ x) := by
      unfold B
      rw [star_mul,cut_star,← tensor_star,mulVec_mulVec,← mul_assoc,← hi.cut_comm,
        mul_assoc,← hi.tensor_comm,← mul_assoc (cut m r s),← mulVec_mulVec,he,
        mulVec_smul]
    have hc : cut m r s *ᵥ (star B *ᵥ x) = star B *ᵥ x := by
      unfold B
      rw [star_mul,cut_star,mulVec_mulVec,← mul_assoc,cut_square]
    have hz : star B *ᵥ x = 0 := by
      by_contra hn
      exact hl (cyclic_bound hr ha hi hn hc he')
    have hb : (fun x ↦ tensor U x y) = B *ᵥ Pi.single y 1 := by
      rw [mulVec_single_one]
      funext i
      simp [B,tensor_cut,restricted,hy]
    have hp := pair_adj (star B) x (Pi.single y 1)
    rw [star_star,hz,star_zero,zero_dotProduct] at hp
    rw [hb,← hp]

theorem pair_expansion (b : OrthonormalBasis (Word m) ℂ (EuclideanSpace ℂ (Word m)))
    (x y : Vec m) :
    star x ⬝ᵥ y = ∑ i, (star x ⬝ᵥ (b i).ofLp) * (star (b i).ofLp ⬝ᵥ y) := by
  have h := b.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [dotProduct_comm,← h]
  exact sum_congr rfl fun i _ ↦ by rw [dotProduct_comm _ (star x),dotProduct_comm y]

theorem pair_real (x y : Vec m) :
    ((star x ⬝ᵥ y) * (star y ⬝ᵥ x)).re = ‖star y ⬝ᵥ x‖^2 := by
  rw [star_dotProduct x y,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem frame_form (hr : r ≤ m) (ha : A ∈ averages (cut m r s)) (hi : Invariant A)
    (x : Vec m) {v : Vec m} (hv : v ∈ orbit m r s) :
    2 * (star x ⬝ᵥ v).re ≤ (cost m r s : ℝ) * form A x + mass v := by
  have hs := average_hermitian ha
  let b := hs.eigenvectorBasis
  have he (i) : A *ᵥ (b i).ofLp = (hs.eigenvalues i : ℂ) • (b i).ofLp := by
    refine (hs.mulVec_eigenvectorBasis i).trans ?_
    funext j
    exact Complex.real_smul
  rw [form,mass,pair_expansion b x v,pair_expansion b x (A *ᵥ x),pair_expansion b v v,
    Complex.re_sum,Complex.re_sum,Complex.re_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hi' : star (b i).ofLp ⬝ᵥ (A *ᵥ x) =
      (hs.eigenvalues i : ℂ) * (star (b i).ofLp ⬝ᵥ x) := by
    have ht := pair_adj A (b i).ofLp x
    rw [show star A = A from hs] at ht
    rw [← ht,he,star_smul,smul_dotProduct,
      smul_eq_mul,Complex.star_def,Complex.conj_ofReal]
  have hp : 0 ≤ hs.eigenvalues i := by
    have ht := average_nonneg ha (b i).ofLp
    have hb : mass (b i).ofLp = 1 := by rw [mass_eq,WithLp.toLp_ofLp]; simp
    rw [form,he,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul,
      show (star (b i).ofLp ⬝ᵥ (b i).ofLp).re = 1 from hb,mul_one] at ht
    exact ht
  rw [hi',mul_left_comm,Complex.re_ofReal_mul,pair_real,pair_real,← mul_assoc]
  by_cases h : 1 ≤ (cost m r s : ℝ) * hs.eigenvalues i
  · apply le_trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))
    rw [norm_mul,star_dotProduct x,Complex.star_def,Complex.norm_conj]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖star (b i).ofLp ⬝ᵥ x‖),
      sq_nonneg (‖star (b i).ofLp ⬝ᵥ x‖ - ‖star (b i).ofLp ⬝ᵥ v‖)]
  rw [low_orthogonal hr ha hi (he i) h hv,mul_zero,Complex.zero_re,mul_zero]
  positivity

theorem orbit_frame (hr : r ≤ m) (s : ℕ) :
    ∃ A ∈ averages (cut m r s), ∀ (x v : Vec m), v ∈ orbit m r s →
      (star x ⬝ᵥ v).re = mass v → mass v ≤ (cost m r s : ℝ) * form A x := by
  obtain ⟨A,ha,hi⟩ := invariant_average (cut m r s)
  exact ⟨A,ha,fun x v hv he ↦ by linarith [frame_form hr ha hi x hv]⟩

end
end
end Sudoku.Compression
