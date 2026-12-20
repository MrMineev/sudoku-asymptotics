module

public import Sudoku.LetterGram
import Mathlib.Tactic.FieldSimp

/-! # Diagonal polynomials for a transformed permutation tensor -/

namespace Sudoku.Compression
@[expose] public section
open Matrix Finset Equiv Real
open scoped Classical
noncomputable section
variable {m : ℕ} {U : LetterMap m} {t : Fin m → ℝ}

theorem mean_product (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) {a : ℝ} (ha : 0 < a)
    (hs : ∑ i, r i = m * a) : ∏ i, r i ≤ a ^ m := by
  calc
    _ ≤ ∏ i, a * exp (r i / a - 1) := by
      apply prod_le_prod₀ (fun i _ ↦ hr i)
      intro i _
      rw [← div_le_iff₀' ha]
      linarith [add_one_le_exp (r i / a - 1)]
    _ = _ := by
      rw [prod_mul_distrib,← exp_sum,sum_sub_distrib,← sum_div,hs]
      simp [ha.ne']

def source (U : LetterMap m) (x : Tuple m) := ∏ i, star U (x i) i

theorem source_bound (hu : U ∈ unitaryGroup _ ℂ) (z : Fin m → ℂ)
    (hz : ∑ i, ‖z i‖^2 = (m:ℝ)) : ‖evaluate (source U) z‖ ≤ 1 := by
  have he : evaluate (source U) z = ∏ i, star ((U *ᵥ star z) i) := by
    simp only [evaluate,source,star_eq_conjTranspose,conjTranspose_apply,Matrix.mulVec,
      dotProduct,star_sum,star_mul,Pi.star_apply,star_star,Fintype.prod_sum,prod_mul_distrib]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hh := length_unitary hu (star z)
  have ht : lengthSq (U *ᵥ star z) = (m:ℝ)*1 := by
    simpa [lengthSq,hz] using hh
  rw [he,norm_prod]
  apply le_of_sq_le_sq _ zero_le_one
  simp only [norm_star,← prod_pow]
  simpa using mean_product _ (fun i ↦ sq_nonneg _) zero_lt_one ht

def target (A : Fin m → LetterMap m) (w : Tuple m → ℂ) (x : Tuple m) :=
  ∑ y, star (w y) * ∏ i, A i (y i) (x i)

theorem target_eval (A : Fin m → LetterMap m) (w : Tuple m → ℂ) (z : Fin m → ℂ) :
    evaluate (target A w) z = ∑ y, star (w y) * ∏ i, (A i *ᵥ z) (y i) := by
  simp only [evaluate,target,sum_mul,mul_assoc,Matrix.mulVec,dotProduct,Fintype.prod_sum,
    prod_mul_distrib,mul_sum]
  rw [sum_comm]

theorem target_bound (hm : 0 < m) (A : Fin m → LetterMap m) (w : Tuple m → ℂ)
    (z : Fin m → ℂ) (hz : ∑ i, lengthSq (A i *ᵥ z) = (m:ℝ)*m) :
    ‖evaluate (target A w) z‖ ≤ √(lengthSq w) * (√(m:ℝ))^m := by
  have hw : 0 ≤ lengthSq w := sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [target_eval]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_star,norm_prod]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hw,pow_right_comm _ m 2,sq_sqrt (Nat.cast_nonneg _)]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ hw
  simp_rw [← prod_pow]
  rw [← Fintype.prod_sum (fun i j ↦ ‖(A i *ᵥ z) j‖^2)]
  exact mean_product _ (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity) hz

def permImage (A : Fin m → LetterMap m) (y : Tuple m) :=
  ∑ σ : Perm (Fin m), ∏ i, A i (y i) (σ i)

theorem perm_pair (hu : U ∈ unitaryGroup _ ℂ) (A : Fin m → LetterMap m)
    (w : Tuple m → ℂ) :
    ∑ σ : Perm (Fin m), ∑ x, source U x * target (fun i ↦ A i * U) w (x ∘ σ) =
      ∑ y, star (w y) * permImage A y := by
  simp only [permImage,target,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have he (x : Tuple m) : source U x = ∏ i, star U (x (σ i)) (σ i) :=
    (Equiv.prod_comp σ (fun i ↦ star U (x i) i)).symm
  have hh (i) : A i = A i * U * star U := by
    rw [mul_assoc,mem_unitaryGroup_iff.mp hu,mul_one]
  have hp : ∏ i, A i (y i) (σ i) =
      ∏ i, ∑ j, (A i * U) (y i) j * star U j (σ i) := by
    apply prod_congr rfl
    intro i _
    exact congrArg (fun M : LetterMap m ↦ M (y i) (σ i)) (hh i)
  let e := Equiv.arrowCongr σ.symm (Equiv.refl (Fin m))
  rw [hp,Fintype.prod_sum,mul_sum,← e.sum_comp (fun x ↦ star (w y) *
    ∏ i, (A i * U) (y i) (x i) * star U (x i) (σ i))]
  apply sum_congr rfl
  intro x _
  rw [he,prod_mul_distrib,mul_comm,mul_assoc]
  rfl

theorem perm_pair_norm (A : Fin m → LetterMap m) :
    ‖∑ y, star (permImage A y) * permImage A y‖ = lengthSq (permImage A) := by
  have h : 0 ≤ lengthSq (permImage A) := sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg h

theorem joint_image_bound {δ γ : ℝ} (hm : 0 < m) (hd : 0 < δ) (hc : 0 ≤ γ)
    {A : Fin m → LetterMap m} (h : JointThin γ A) :
    √(lengthSq (permImage A)) ≤ (√(m:ℝ))^m *
      exp ((m:ℝ) * (2*δ - 1 + toll δ * γ)) := by
  obtain ⟨U,hu,t,ht,h1,hs,he⟩ := joint_diagonal hm hc h
  let w := permImage A
  have hw : 0 ≤ lengthSq w := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb := diagonal_bound hd (source U) (target (fun i ↦ A i * U) w)
    t ht h1 (B := √(lengthSq w) * (√(m:ℝ))^m) (by positivity) (source_bound hu)
    fun z hz ↦ target_bound hm _ w z (by rw [he,hz])
  rw [perm_pair hu A w,show w = permImage A from rfl,perm_pair_norm] at hb
  rcases hw.eq_or_lt with hn | hp
  · change 0 = lengthSq (permImage A) at hn
    rw [← hn,sqrt_zero]
    positivity
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hp)
  rw [mul_self_sqrt hw,← mul_assoc]
  apply hb.trans
  have hδ : 0 < toll δ := div_pos (by positivity)
    (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hs hδ.le]

theorem perm_image_bound {δ γ : ℝ} (hm : 0 < m) (hd : 0 < δ) (hc : 0 ≤ γ)
    {A : Fin m → LetterMap m} (h : ∀ i, Thin γ (A i)) :
    √(lengthSq (permImage A)) ≤ (√(m:ℝ))^m *
      exp ((m:ℝ) * (2*δ - 1 + toll δ * γ)) :=
  joint_image_bound hm hd hc (joint_of_thin hm h)

theorem joint_permutation {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {m : ℕ}, 0 < m → ∀ A : Fin m → LetterMap m,
      JointThin γ A →
      (m:ℝ)^m * lengthSq (permImage A) ≤ (m.factorial:ℝ)^2 * exp (η * m) := by
  let δ := η/8
  have hd : 0 < δ := by unfold δ; positivity
  have ht : 0 < toll δ := div_pos (by positivity)
    (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  let γ := η/4 / toll δ
  have hc : 0 < γ := by unfold γ; positivity
  refine ⟨γ,hc,?_⟩
  intro n hn A h
  have he : 2*δ - 1 + toll δ * γ = η/2 - 1 := by
    rw [show toll δ * γ = η/4 from mul_div_cancel₀ _ ht.ne']
    unfold δ
    ring
  have hb := pow_le_pow_left₀ (sqrt_nonneg _) (joint_image_bound hn hd hc.le h) 2
  rw [he,sq_sqrt (show 0 ≤ lengthSq (permImage A) from sum_nonneg fun _ _ ↦ sq_nonneg _),
    mul_pow,pow_right_comm _ n 2,
    sq_sqrt (Nat.cast_nonneg _)] at hb
  apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ (n:ℝ)^n)).trans
  rw [← mul_assoc,← sq,← mul_pow,show (n:ℝ)*(η/2-1) = η*n/2 - n*1 by ring,
    exp_sub,exp_nat_mul,show (n:ℝ)^n * (exp (η*n/2) / exp 1 ^ n) =
      ((n:ℝ)/exp 1)^n * exp (η*n/2) by rw [div_pow]; ring,mul_pow,← exp_nat_mul]
  rw [show ((2:ℕ):ℝ) * (η*n/2) = η*n by push_cast; ring]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Matching.factorial_lower n) _) (exp_pos _).le

theorem thin_permutation {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {m : ℕ}, 0 < m → ∀ A : Fin m → LetterMap m,
      (∀ i, Thin γ (A i)) →
      (m:ℝ)^m * lengthSq (permImage A) ≤ (m.factorial:ℝ)^2 * exp (η * m) := by
  obtain ⟨γ,hγ,h⟩ := joint_permutation hη
  exact ⟨γ,hγ,fun hm A ha ↦ h hm A (joint_of_thin hm ha)⟩

end
end
end Sudoku.Compression
