module

public import Sudoku.SparseProjection

/-! # A trace lower bound on a cyclic subspace

Start at a sparse eigenvector. Every rotated projection fixes a nonzero
vector of the cyclic subspace, so its trace there is at least one.
-/

namespace Sudoku.Compression
@[expose] public section
open Matrix Finset Module
open scoped Classical
noncomputable section
variable {m r s : ℕ} {A : WordMap m} {a : ℝ}

abbrev Vec (m : ℕ) := Word m → ℂ

def mass (x : Vec m) := (star x ⬝ᵥ x).re

theorem mass_eq (x : Vec m) : mass x = ‖WithLp.toLp 2 x‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

theorem mass_pos {x : Vec m} (hx : x ≠ 0) : 0 < mass x := by
  rw [mass_eq]
  exact pow_pos (norm_pos_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h)) _

theorem pair_adj (B : WordMap m) (x y : Vec m) :
    star (B *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (star B *ᵥ y) := by
  rw [star_mulVec,dotProduct_mulVec,star_eq_conjTranspose]

theorem mass_unitary {B : WordMap m} (hb : B ∈ unitaryGroup _ ℂ) (x : Vec m) :
    mass (B *ᵥ x) = mass x := by
  rw [mass,pair_adj,mulVec_mulVec,Unitary.star_mul_self_of_mem hb,one_mulVec]
  rfl

theorem turn_form (r s : ℕ) (U : LetterMap m) (x : Vec m) :
    form (tensor U * cut m r s * star (tensor U)) x =
      mass (cut m r s *ᵥ (star (tensor U) *ᵥ x)) := by
  rw [mass,pair_adj,cut_star,mulVec_mulVec _ (cut m r s) (cut m r s),cut_square,
    pair_adj,star_star,mulVec_mulVec,mulVec_mulVec,mul_assoc]
  rfl

theorem average_nonneg (ha : A ∈ averages (cut m r s)) (x : Vec m) :
    0 ≤ form A x := by
  simpa using form_average ha (fun _ : Unit ↦ x) (c := 0) (fun U _ ↦ by
    simp only [turn_form,mass_eq]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem pair_sq (x y : Vec m) : ‖star x ⬝ᵥ y‖^2 ≤ mass x * mass y := by
  rw [mass_eq,mass_eq,← mul_pow,dotProduct_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 x) (WithLp.toLp 2 y)) _

structure BasisData (V : Submodule ℂ (Vec m)) where
  vec : Fin (finrank ℂ V) → Vec m
  mem : ∀ i, vec i ∈ V
  unit : ∀ i, mass (vec i) = 1
  parseval : ∀ x ∈ V, mass x = ∑ i, ‖star x ⬝ᵥ vec i‖^2

theorem basis_data (V : Submodule ℂ (Vec m)) : Nonempty (BasisData V) := by
  let e := WithLp.linearEquiv 2 ℂ (Vec m)
  let W : Submodule ℂ (EuclideanSpace ℂ (Word m)) := V.comap e.toLinearMap
  have hd : finrank ℂ W = finrank ℂ V :=
    (e.ofSubmodules W V (Submodule.map_comap_eq_of_surjective e.surjective V)).finrank_eq
  let b := (stdOrthonormalBasis ℂ W).reindex (finCongr hd)
  refine ⟨⟨fun i ↦ (b i).val.ofLp,fun i ↦ (b i).property,?_,?_⟩⟩
  · intro i
    rw [mass_eq,WithLp.toLp_ofLp,Submodule.norm_coe]
    simp
  intro x hx
  let y : W := ⟨WithLp.toLp 2 x,hx⟩
  have he := congrArg Complex.re (b.sum_inner_mul_inner y y)
  rw [Complex.re_sum] at he
  have hi (i) : (inner ℂ y (b i) * inner ℂ (b i) y).re =
      ‖star x ⬝ᵥ (b i).val.ofLp‖^2 := by
    rw [← inner_conj_symm (b i) y,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re,
      Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  simp_rw [hi] at he
  rw [he,Submodule.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

def applyTo (w : Vec m) : WordMap m →ₗ[ℂ] Vec m where
  toFun B := B *ᵥ w
  map_add' _ _ := add_mulVec _ _ _
  map_smul' _ _ := Matrix.smul_mulVec _ _ _

theorem cyclic_bound (hr : r ≤ m) (ha : A ∈ averages (cut m r s)) (hi : Invariant A)
    {w : Vec m} (hw : w ≠ 0) (hc : cut m r s *ᵥ w = w)
    (he : A *ᵥ w = (a:ℂ) • w) : 1 ≤ (cost m r s : ℝ) * a := by
  let V := (channels m r s).map (applyTo w)
  have hd : finrank ℂ V ≤ cost m r s :=
    (Submodule.finrank_map_le _ _).trans (channel_dimension hr s)
  have hv (U : LetterMap m) : tensor U *ᵥ w ∈ V := by
    refine ⟨restricted r s U,Submodule.subset_span ⟨U,rfl⟩,?_⟩
    change restricted r s U *ᵥ w = _
    rw [← tensor_cut,← mulVec_mulVec,hc]
  have hE (x) (hx : x ∈ V) : A *ᵥ x = (a:ℂ) • x := by
    obtain ⟨B,hB,rfl⟩ := hx
    induction hB using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨U,rfl⟩ := h
      change A *ᵥ (restricted r s U *ᵥ w) = _ • (restricted r s U *ᵥ w)
      rw [← tensor_cut,← mulVec_mulVec,hc,mulVec_mulVec,← hi.tensor_comm,← mulVec_mulVec,
        he,mulVec_smul]
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add,mulVec_add,hx,hy,smul_add]
    | smul b _ _ hx => rw [map_smul,mulVec_smul,hx,smul_comm]
  obtain ⟨b⟩ := basis_data V
  have ht : 1 ≤ ∑ i, form A (b.vec i) := by
    apply form_average ha
    intro U hu
    have hu' := tensor_unitary hu
    apply le_of_mul_le_mul_left _ (mass_pos hw)
    rw [mul_one,mul_sum]
    conv_lhs => rw [← mass_unitary hu' w,b.parseval _ (hv U)]
    apply sum_le_sum
    intro i _
    rw [turn_form,pair_adj]
    apply le_trans _ (pair_sq w _)
    conv_lhs => rw [← hc,pair_adj,cut_star]
  have hf (i) : form A (b.vec i) = a := by
    rw [form,hE _ (b.mem i),dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul]
    exact (congrArg (a * ·) (b.unit i)).trans (mul_one _)
  simp only [hf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hp : 0 ≤ a := nonneg_of_mul_nonneg_right (zero_le_one.trans ht)
    (by exact_mod_cast (show 0 < finrank ℂ V from Nat.pos_of_ne_zero fun he ↦ by
      norm_num [he] at ht))
  exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hp)

end
end
end Sudoku.Compression
