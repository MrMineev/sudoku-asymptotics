module

public import Sudoku.ManyRows

/-! # Fourier frames for weighted samples, with the original balance divisor -/

namespace Sudoku.Pinning
@[expose] public section
open Network Masking Finset
open scoped Classical BigOperators
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

abbrev Weight (m : ℕ) := Sample m → ℝ

def readout (a : Weight m) (p : Mask m) (x : Labels m) :=
  𝔼 z : Skeleton m, a ((sampleEquiv m).symm z).val * ∏ i, component (p i) (z.val i) (x i)

def spectrum (a : Weight m) (z : Cell m → ℂ) (c : Centres m) : Output m :=
  ∑ r, (frequencyWeight z r * (a r : ℂ)) • observation c r

def transform (a : Weight m) (ζ : ℂ) (c : Frequencies m q → Centres m) : Output m :=
  (skeletonCount m : ℂ)⁻¹ • ((q : ℂ) ^ (m^2))⁻¹ •
    ∑ k, spectrum a (phase ζ k) (c k)

def pair (a : Weight m) (d : Degree m) : Output m →ₗ[ℂ] ℂ where
  toFun f := ∑ p ∈ masks d, ∑ x, (readout a p x : ℂ) * f p x
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' t f := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,mul_left_comm t]

theorem pair_apply (a : Weight m) (d : Degree m) (f : Output m) :
    pair a d f = ∑ p ∈ masks d, ∑ x, (readout a p x : ℂ) * f p x := rfl

theorem pair_observe (a : Weight m) (d : Degree m) (r : Sample m) (c : Centres m) :
    pair a d (observation c r) = pair a d (observation 0 r) := by
  have he (t : Centres m) : pair a d (observation t r) =
      (Fintype.card (Skeleton m) : ℂ)⁻¹ * ∑ z : Skeleton m,
        (a ((sampleEquiv m).symm z).val : ℂ) * ∑ p ∈ masks d, ∑ x : Labels m,
          (∏ i, (component (p i) (z.val i) (x i) : ℂ)) * observation t r p x := by
    simp only [pair_apply,readout,expect_univ,NNRat.smul_def,NNRat.cast_inv,
      NNRat.cast_natCast,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_sum,Complex.ofReal_prod,mul_assoc,sum_mul,← mul_sum]
    refine congrArg ((Fintype.card (Skeleton m) : ℂ)⁻¹ * ·) ?_
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
  have hf (z : Skeleton m) (t : Centres m) :
      ∑ p ∈ masks d, ∑ x : Labels m,
          (∏ i, (component (p i) (z.val i) (x i) : ℂ)) * observation t r p x =
      ∏ i, ∑ S ∈ SymbolAction.marks m (d i).val, ∑ j,
        (component S (z.val i) j : ℂ) * sample (t i) S (fun s ↦ r s i) j := by
    simp only [observation,masks,← prod_mul_distrib,prod_univ_sum,Fintype.piFinset_univ]
  rw [he,he]
  refine congrArg ((Fintype.card (Skeleton m) : ℂ)⁻¹ * ·) ?_
  apply sum_congr rfl
  intro z _
  rw [hf,hf]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ ↦
    sample_pair (c i) (z.val i) (fun s ↦ r s i) (Nat.le_of_lt_succ (d i).isLt))

theorem pair_transform (a : Weight m) (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q)
    (c : Frequencies m q → Centres m) (d : Degree m) :
    pair a d (transform a ζ c) = pair a d (fun p x ↦ ↑(readout a p x)) := by
  have he : (fun p x ↦ (readout a p x : ℂ)) = (skeletonCount m : ℂ)⁻¹ •
      ∑ z : Skeleton m, (a ((sampleEquiv m).symm z).val : ℂ) •
        observation 0 ((sampleEquiv m).symm z).val := by
    funext p x
    have hh (z : Skeleton m) :
        observation 0 ((sampleEquiv m).symm z).val p x =
          ∏ i, (component (p i) (z.val i) (x i) : ℂ) :=
      prod_congr rfl fun i _ ↦ sample_zero (p i) (z.val i) (x i)
    simp only [readout,skeletonCount,expect_univ,NNRat.smul_def,NNRat.cast_inv,
      NNRat.cast_natCast,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_sum,Complex.ofReal_prod,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,hh]
  rw [he]
  simp only [transform,spectrum,map_smul,map_sum,smul_eq_mul,pair_observe,mul_assoc]
  rw [weighted_balance hz hq (fun r ↦ (a r : ℂ) * pair a d (observation 0 r))]

theorem weighted_degree (a : Weight m) (d : Degree m) (f : Output m)
    (hf : pair a d f = pair a d (fun p x ↦ ↑(readout a p x))) :
    ∑ p ∈ masks d, (𝔼 x, readout a p x ^ 2) ≤ ∑ p ∈ masks d, outputEnergy f p := by
  have h := congrArg Complex.re hf
  simp only [pair_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at h
  have hh : 0 ≤ ∑ p ∈ masks d, ∑ x,
      (‖f p x‖^2 + readout a p x * readout a p x - 2 * (readout a p x * (f p x).re)) := by
    apply sum_nonneg
    intro p _
    apply sum_nonneg
    intro x _
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg ((f p x).re - readout a p x),sq_nonneg (f p x).im]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,h] at hh
  simp only [outputEnergy,expect_univ,NNRat.smul_def,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [← sq] at hh
  linarith

theorem weighted_frame (a : Weight m) (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q)
    (c : Frequencies m q → Centres m) (P : Finset (Mask m))
    (hP : ∀ p ∈ P, ∀ r, degrees r = degrees p → r ∈ P) :
    √(∑ p ∈ P, 𝔼 x, readout a p x ^ 2) ≤
      (∑ k, joint P (spectrum a (phase ζ k) (c k))) / (q:ℝ)^(m^2) / skeletonCount m := by
  apply le_trans (b := joint P (transform a ζ c))
  · apply Real.sqrt_le_sqrt
    have hd (p) (hp : p ∈ P) : degrees p ∈ P.image degrees := mem_image_of_mem _ hp
    rw [← sum_fiberwise_of_maps_to hd,← sum_fiberwise_of_maps_to hd (outputEnergy _)]
    apply sum_le_sum
    intro d h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have hh : P.filter (fun r ↦ degrees r = degrees p) = masks (degrees p) := by
      ext r
      simp [masks_eq,and_iff_right_of_imp (hP p hp r)]
    rw [hh]
    exact weighted_degree a _ _ (pair_transform a hz hq c _)
  rw [transform,joint_smul,joint_smul,norm_inv,norm_inv,norm_pow,Complex.norm_natCast,
    Complex.norm_natCast,div_eq_inv_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (joint_sum _ _ _) (by positivity))
    (by positivity)

end
end
end Sudoku.Pinning
