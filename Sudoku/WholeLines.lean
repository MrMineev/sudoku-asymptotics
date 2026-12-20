module

public import Sudoku.WholeBoxes
public import Sudoku.RectangleAsymptotic
import Mathlib.Tactic.Linarith

/-! # Polar moments for a line of any number of whole boxes

Zero padding allows the graph expansion to use the same ambient edge set
for every rectangle. The two polar factors have identical Gram matrices.
-/

namespace Sudoku.Whole
@[expose] public section
open Network Rect Rect.Stack Finset SymbolAction Function
open scoped Classical BigOperators
noncomputable section
variable {m k : ℕ}

def response (b : Bool) (i : Fin m) (z : Lists m k) (t : X m) :=
  if hi : i.val < k then polar m b (z.val ⟨i.val,hi⟩) t else 0

def moments (k : ℕ) (b : Bool) : Moments m :=
  fun S x ↦ 𝔼 z : Lists m k, ∏ i ∈ S, response b i z (x i)

theorem moment_norm (b : Bool) (S : Finset (Fin m)) :
    rms (moments k b S) = rms (moments k true S) := by
  have he (c : Bool) : rms (moments k c S)^2 =
      𝔼 z : Lists m k, 𝔼 w : Lists m k,
        ∏ i ∈ S, 𝔼 j, response c i z j * response c i w j := by
    unfold moments
    simpa only [one_mul] using weighted_gram (fun _ : Lists m k ↦ (1:ℝ)) S (response c)
  apply (sq_eq_sq₀ (rms_nonneg _) (rms_nonneg _)).mp
  rw [he,he]
  refine expect_congr rfl fun z _ ↦ expect_congr rfl fun w _ ↦ prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val < k <;> simp [response,hi,polar_gram]

theorem moments_stack (f : Placement m 0) (S : Finset (Fin m)) :
    moments k true S = stackMoments k f S := by
  have := words_nonempty m
  have ha (π : BoxOrder m 0) (y : Fin k → X m) :
      Admissible (permuted f π) y ↔ ListOK y :=
    ⟨And.left,fun hy ↦ ⟨hy,fun _ p ↦ Fin.elim0 p.1⟩⟩
  funext x
  symm
  unfold stackMoments responses
  rw [← univ_product_univ,expect_product]
  refine (expect_congr rfl (g := fun _ ↦ moments k true S x) (fun π _ ↦ ?_)).trans
    (Fintype.expect_const _)
  simp only [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
    sampleDensity,stackDensity,ha,ite_mul,zero_mul,← sum_filter,← mul_sum,Rect.scale,U_zero,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,NNRat.cast_pow]
  rw [sum_subtype _ (fun _ ↦ mem_filter.trans (and_iff_right (mem_univ _)))]
  rw [inv_div,div_mul_eq_mul_div,← mul_div_assoc,← mul_assoc,inv_mul_cancel₀
    (by positivity),one_mul,div_eq_inv_mul]
  simp only [moments,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast]
  rfl

def LineBound (m k : ℕ) (D : ℝ) :=
  ∃ w : ℕ → ℝ, (∀ b, StackBounds (moments (m := m) k b) w) ∧
    ∀ a ≤ k, Sudoku.energy w a ≤ ((a:ℝ)/m * D)^2

theorem line_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m in Filter.atTop, ∀ k ≤ m, LineBound m k D := by
  obtain ⟨D,hd,hv⟩ := interior_spectrum
  obtain ⟨B,hb,hbnd⟩ := boundary_uniform
  refine ⟨max B (2*D),le_trans hb (le_max_left _ _),?_⟩
  filter_upwards [hv,hbnd,Filter.eventually_ge_atTop 1] with m hv hs hm k hk
  have hf : Feasible m k 0 := ⟨hm,hk,Or.inl rfl⟩
  suffices ∃ R : ℝ, 0 ≤ R ∧ R ≤ max B (2*D) ∧ LocalEnergy m k 0 R by
    obtain ⟨R,hr,hle,w,hw,he⟩ := this
    refine ⟨w,fun b S hS ↦ ?_,fun a ha ↦ (he a ha).trans ?_⟩
    · let f : Placement m 0 := ⟨forbidden (Nat.zero_le m),forbidden_inj _⟩
      rw [moment_norm,moments_stack f]
      exact hw f S hS
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hle (by positivity)) _
  by_cases he : Boundary m k
  · exact ⟨B,hb,le_max_left _ _,hs _ _ hf he⟩
  unfold Boundary at he
  exact ⟨2*D,by positivity,le_max_right _ _,
    local_spectrum hf (by omega) _ (hv _ _ (by omega) (by omega) hf.1)⟩

def permute (σ : Equiv.Perm (Symbol m)) : Equiv.Perm (Lists m k) where
  toFun z := ⟨act σ ∘ z.val,fun s ↦ z.property (σ s)⟩
  invFun z := ⟨act σ.symm ∘ z.val,fun s ↦ z.property (σ.symm s)⟩
  left_inv z := Subtype.ext (funext fun i ↦ (act σ).left_inv (z.val i))
  right_inv z := Subtype.ext (funext fun i ↦ (act σ).right_inv (z.val i))

variable {b : Bool} {S : Finset (Fin m)} {i : Fin m}

theorem moment_act (σ : Equiv.Perm (Symbol m)) (x : Fin m → X m) :
    moments k b S (act σ ∘ x) = moments k b S x := by
  symm
  apply Fintype.expect_equiv (permute σ)
  intro z
  apply prod_congr rfl
  intro j _
  by_cases h : j.val < k <;> simp [response,h,permute,(polar_feature m b).symbols]

theorem moment_one (k : ℕ) (b : Bool) (i : Fin m) (x : Fin m → X m) :
    moments k b {i} x = 0 := by
  have := words_nonempty m
  have he (y : X m) : (𝔼 z : Lists m k, response b i z y) = moments k b {i} x := by
    obtain ⟨σ,hσ⟩ := relabel_transitive (x i) y
    rw [← moment_act σ x]
    simp [moments,show act σ (x i) = y from hσ]
  rw [← Fintype.expect_const (ι := X m) (moments k b {i} x),← funext he,expect_comm]
  have hz (z : Lists m k) : (𝔼 y, response b i z y) = 0 := by
    by_cases h : i.val < k <;> simp [response,h,expect_univ,(polar_feature m b).centred]
  simp [hz]

open Matrix

def sectionMatrix (k : ℕ) (b : Bool) (S : Finset (Fin m)) (i : Fin m) :
    Matrix (Fin m → X m) (X m) ℝ :=
  .of fun x j ↦ moments k b S (update x i j)

theorem section_eq (hi : i ∈ S) (x : Fin m → X m) (j : X m) :
    sectionMatrix k b S i x j = 𝔼 z : Lists m k, response b i z j *
      ∏ r ∈ S.erase i, response b r z (x r) := by
  apply expect_congr rfl
  intro z _
  rw [← mul_prod_erase _ _ hi,update_self]
  exact congrArg (_ * ·) (prod_congr rfl fun r hr ↦
    congrArg (response b r z) (update_of_ne (mem_erase.mp hr).1 j x))

theorem section_invariant (hi : i ∈ S) :
    Invariant ((sectionMatrix k b S i)ᵀ * sectionMatrix k b S i) where
  symbols σ v w := by
    let p : Equiv.Perm (Fin m → X m) := Equiv.arrowCongr (Equiv.refl _) (act σ)
    have he (x : Fin m → X m) (y : X m) :
        sectionMatrix k b S i (p x) (act σ y) = sectionMatrix k b S i x y := by
      have hh : update (p x) i (act σ y) = act σ ∘ update x i y := by
        funext r
        by_cases hr : r = i
        · simp [hr]
        simp only [Function.comp_apply,update_of_ne hr]
        rfl
      exact (congrArg (moments k b S) hh).trans (moment_act _ _)
    symm
    simp only [Matrix.mul_apply,transpose_apply]
    exact Fintype.sum_equiv p _ _ fun x ↦ by rw [he,he]
  rows w π v := by
    have he (x) : sectionMatrix k b S i x (letters π v) = sectionMatrix k b S i x v := by
      rw [section_eq hi,section_eq hi]
      by_cases h : i.val < k <;> simp [response,h,(polar_feature m b).letters _ π v]
    simp only [Matrix.mul_apply,transpose_apply,he]
  centred v := by
    have hz (z : Lists m k) : ∑ j, response b i z j = 0 := by
      by_cases h : i.val < k <;> simp [response,h,(polar_feature m b).centred]
    have he (x) : ∑ j, sectionMatrix k b S i x j = 0 := by
      simp only [section_eq hi,expect_univ,NNRat.smul_def,← Finset.mul_sum]
      rw [sum_comm]
      simp only [← sum_mul,hz,zero_mul,sum_const_zero,mul_zero]
    simp only [Matrix.mul_apply,transpose_apply]
    rw [sum_comm]
    simp only [← mul_sum,he,mul_zero,sum_const_zero]

theorem moment_flat (hm : 8 ≤ m) {w : ℕ → ℝ} (hw : StackBounds (m := m) (moments k b) w)
    (hi : i ∈ S) : FlatBound (moments k b S) i ((4/(m:ℝ))^2 * w S.card) := by
  have := words_nonempty m
  intro u
  apply (matrix_flat _ hm (section_invariant (k := k) (b := b) hi) u).trans
  change (4/(m:ℝ))^4 * (𝔼 x, 𝔼 j, moments k b S (update x i j) ^ 2) * _ ≤ _
  rw [resample i (fun x ↦ moments k b S x ^ 2),← rms_sq,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (rms_nonneg _) (hw S ⟨_,hi⟩) _) (by positivity))
    (expect_nonneg fun _ _ ↦ sq_nonneg _)

end
end
end Sudoku.Whole
