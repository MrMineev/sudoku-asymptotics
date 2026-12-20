module

public import Sudoku.RectanglePermanent
public import Sudoku.DampedTest
import Mathlib.Tactic.FieldSimp

/-! # Contract unused permutation slots with the uniform unit vector -/

namespace Sudoku.Rect.ThinStack
@[expose] public section
open Compression Matrix Finset Real
open scoped Classical
noncomputable section
variable {m k : ℕ} {γ : ℝ}

abbrev Maps (m k : ℕ) := Fin k → LetterMap m
abbrev Output (m k : ℕ) := Fin k → Fin m

def uniform (u : Fin m) : LetterMap m :=
  Matrix.of fun i _ ↦ if i = u then (↑(√(m:ℝ)) : ℂ)⁻¹ else 0

theorem uniform_contract (u : Fin m) (z : Fin m → ℂ) (hz : lengthSq z = 1) :
    lengthSq (uniform u *ᵥ z) ≤ 1 := by
  have hm : 0 < m := u.pos
  have he (i) : (uniform u *ᵥ z) i =
      if i = u then (↑(√(m:ℝ)) : ℂ)⁻¹ * ∑ j, z j else 0 := by
    by_cases hi : i = u <;> simp [uniform,mulVec,dotProduct,hi,Finset.mul_sum]
  have hb := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m ↦ (1:ℝ)) (fun j ↦ ‖z j‖)
  unfold lengthSq at hz
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hz] at hb
  simp only [lengthSq,he,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),
    sum_ite_eq',mem_univ,ite_true,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),mul_pow,inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < m),mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hb

theorem uniform_trace (u : Fin m) :
    (Matrix.trace (star (uniform u) * uniform u)).re = 1 := by
  have hm : 0 < m := u.pos
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,star_eq_conjTranspose,uniform,
    mul_ite,← sq,sq_sqrt,← Complex.ofReal_inv,
    ← Complex.ofReal_pow,hm.ne']

def extend (b : Fin k ↪ Fin m) (u : Fin m) (A : Maps m k) (i : Fin m) :=
  (slot b i).elim (uniform u) A

def extendOutput (b : Fin k ↪ Fin m) (u : Fin m) (y : Output m k) (i : Fin m) :=
  (slot b i).elim u y

theorem extend_joint (b : Fin k ↪ Fin m) (u : Fin m) (hk : 0 < k) (hg : 1 ≤ m * γ^2)
    {A : Maps m k} (ha : ∀ i, Thin γ (A i)) : JointThin γ (extend b u A) := by
  refine ⟨fun z hz ↦ ?_,fun i z hz ↦ ?_,fun i ↦ ?_⟩
  · let j : Fin k := ⟨0,hk⟩
    apply lt_of_lt_of_le _ (single_le_sum (f := fun i ↦ lengthSq (extend b u A i *ᵥ z))
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ (b j)))
    rw [extend,(slot_some b _ _).mpr rfl]
    exact (ha j).pos _ hz
  · unfold extend
    cases slot b i with
    | none => exact uniform_contract u z hz
    | some j => exact (ha j).contract z hz
  unfold extend
  cases slot b i with
  | none => exact (uniform_trace u).le.trans hg
  | some j => exact (ha j).trace

def injectImage (A : Maps m k) (y : Output m k) :=
  (∑ a : Fin k ↪ Fin m, ∏ i, A i (y i) (a i)) / Fintype.card (Fin k ↪ Fin m)

theorem extend_image (b : Fin k ↪ Fin m) (u : Fin m) (A : Maps m k) (y : Output m k) :
    permImage (extend b u A) (extendOutput b u y) =
      (m.factorial : ℂ) * (↑(√(m:ℝ)) : ℂ)⁻¹ ^ (m-k) * injectImage A y := by
  let S := univ.image b
  have hs : S.card = k := by simp [S,card_image_of_injective _ b.injective]
  let g (a : Fin k ↪ Fin m) := ∏ i, A i (y i) (a i)
  have he := perm_average b g
  rw [Fintype.card_fin] at he
  unfold injectImage
  rw [he,mul_right_comm,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    permImage,Finset.sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [← prod_mul_prod_compl S]
  congr 1
  · unfold S
    rw [prod_image b.injective.injOn]
    apply prod_congr rfl
    intro i _
    rw [extend,extendOutput,(slot_some b _ i).mpr rfl]
    rfl
  rw [← show Sᶜ.card = m-k by rw [card_compl,hs,Fintype.card_fin],← prod_const]
  apply prod_congr rfl
  intro i hi
  have hn : ¬ ∃ j, b j = i := by simpa [S] using hi
  simp [extend,extendOutput,slot,hn,uniform]

def Budget (m : ℕ) (γ η : ℝ) :=
  ∀ A : Fin m → LetterMap m, JointThin γ A →
    (m:ℝ)^m * lengthSq (permImage A) ≤ (m.factorial:ℝ)^2 * exp (η*m)

theorem injection_bound {η : ℝ} (hb : Budget m γ η) (hk : 0 < k) (hm : k ≤ m)
    (hg : 1 ≤ m * γ^2) {A : Maps m k} (ha : ∀ i, Thin γ (A i)) :
    (m:ℝ)^k * lengthSq (injectImage A) ≤ exp (η*m) := by
  let b : Fin k ↪ Fin m := Fin.castLEEmb hm
  let u : Fin m := ⟨0,by omega⟩
  have h0 : 0 < m := u.pos
  have hi : Function.Injective (extendOutput b u) := by
    intro x y h
    funext i
    simpa only [extendOutput,(slot_some b _ i).mpr rfl,Option.elim_some] using congrFun h (b i)
  have ht := hb _ (extend_joint b u hk hg ha)
  have hl : (∑ y, ‖permImage (extend b u A) (extendOutput b u y)‖^2) ≤
      lengthSq (permImage (extend b u A)) := by
    rw [← sum_image (f := fun y ↦ ‖permImage (extend b u A) y‖^2) hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have hw := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (m:ℝ)^m)).trans ht
  simp only [extend_image,norm_mul,Complex.norm_natCast,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,inv_pow,
    pow_right_comm (√(m:ℝ)) _ 2,sq_sqrt (Nat.cast_nonneg _),← Finset.mul_sum] at hw
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m.factorial:ℝ)^2)
  apply le_trans _ hw
  rw [← pow_sub_mul_pow (m:ℝ) hm]
  unfold lengthSq
  exact le_of_eq (by field_simp)

end
end
end Sudoku.Rect.ThinStack
