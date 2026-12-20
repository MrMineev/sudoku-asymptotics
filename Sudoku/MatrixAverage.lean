module

public import Sudoku.SparseCost
public import Mathlib.Analysis.Matrix.Normed

/-! # Invariant averaging in a closed convex hull

Minimize the Frobenius norm. This avoids integration and retains every
closed convex bound common to the rotated matrices.
-/

namespace Sudoku.Compression
@[expose] public section
open Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}

theorem square_trace (A : Matrix n n ℂ) : (A * star A).trace = (‖A‖ : ℂ)^2 := by
  rw [← Complex.ofReal_pow,frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp [Matrix.trace,Matrix.mul_apply,Complex.mul_conj']

theorem rotated_norm {U : Matrix n n ℂ} (hu : U ∈ unitaryGroup _ ℂ)
    (A : Matrix n n ℂ) : ‖U * A * star U‖ = ‖A‖ := by
  have hi := Unitary.star_mul_self_of_mem hu
  have he : (U * A * star U * star (U * A * star U)).trace = (A * star A).trace := by
    rw [star_mul,star_mul,star_star,← mul_assoc,← mul_assoc,Matrix.mul_assoc _ (star U) U,
      hi,mul_one,trace_mul_cycle,← mul_assoc,hi,one_mul]
  rw [square_trace,square_trace,← Complex.ofReal_pow,← Complex.ofReal_pow,
    Complex.ofReal_inj] at he
  nlinarith [norm_nonneg A,norm_nonneg (U * A * star U)]

theorem midpoint_trace (A B : Matrix n n ℂ) :
    ‖A+B‖^2 + ‖A-B‖^2 = 2 * (‖A‖^2 + ‖B‖^2) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← square_trace,star_add,star_sub,add_mul,mul_add,sub_mul,mul_sub,
    trace_add,trace_sub]
  ring

def turns (P : WordMap m) : Set (WordMap m) :=
  {A | ∃ U ∈ unitaryGroup (Fin m) ℂ, A = tensor U * P * star (tensor U)}

def averages (P : WordMap m) := closure (convexHull ℝ (turns P))

theorem turns_self (P : WordMap m) : P ∈ turns P :=
  ⟨1,one_mem _,by rw [tensor_one,star_one,one_mul,mul_one]⟩

theorem average_rule {P A : WordMap m} (ha : A ∈ averages P) {s : Set (WordMap m)}
    (hc : IsClosed s) (hv : Convex ℝ s) (h : ∀ U ∈ unitaryGroup (Fin m) ℂ,
      tensor U * P * star (tensor U) ∈ s) : A ∈ s := by
  apply closure_minimal (convexHull_min _ hv) hc ha
  rintro _ ⟨U,hu,rfl⟩
  exact h U hu

theorem average_turn {P A : WordMap m} (ha : A ∈ averages P)
    {U : LetterMap m} (hu : U ∈ unitaryGroup _ ℂ) :
    tensor U * A * star (tensor U) ∈ averages P := by
  let L : WordMap m →ₗ[ℝ] WordMap m :=
    { toFun B := tensor U * B * star (tensor U)
      map_add' _ _ := by rw [mul_add,add_mul]
      map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl }
  have hl : L '' turns P ⊆ turns P := by
    rintro _ ⟨_,⟨V,hv,rfl⟩,rfl⟩
    refine ⟨U*V,mul_mem hu hv,?_⟩
    change tensor U * _ * _ = _
    rw [tensor_mul,star_mul]
    simp only [mul_assoc]
  have hi : Set.MapsTo L (convexHull ℝ (turns P)) (convexHull ℝ (turns P)) := by
    rw [Set.mapsTo_iff_image_subset,L.image_convexHull]
    exact convexHull_mono hl
  exact hi.closure L.continuous_of_finiteDimensional ha

theorem invariant_average (P : WordMap m) :
    ∃ A ∈ averages P, ∀ U ∈ unitaryGroup (Fin m) ℂ, tensor U * A = A * tensor U := by
  have hp : P ∈ averages P := subset_closure (subset_convexHull ℝ _ (turns_self P))
  have hc : IsCompact (averages P ∩ Metric.closedBall 0 ‖P‖) :=
    (isCompact_closedBall _ _).inter_left isClosed_closure
  obtain ⟨A,⟨ha,hb⟩,hmin⟩ := hc.exists_isMinOn ⟨P,hp,by simp⟩ continuous_norm.continuousOn
  refine ⟨A,ha,?_⟩
  intro U hu
  let B := tensor U * A * star (tensor U)
  have he : ‖B‖ = ‖A‖ := rotated_norm (tensor_unitary hu) A
  have hm (X) (hx : X ∈ averages P) : ‖A‖ ≤ ‖X‖ := by
    by_cases h : ‖X‖ ≤ ‖P‖
    · exact hmin ⟨hx,by simpa⟩
    exact (show ‖A‖ ≤ ‖P‖ by simpa using hb).trans (le_of_not_ge h)
  have hd : (2:ℝ) * ‖A‖ ≤ ‖A+B‖ := by
    have ht := hm _ ((convex_convexHull ℝ (turns P)).closure ha
      (show B ∈ averages P from average_turn ha hu) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    rw [← smul_add,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at ht
    linarith
  have hz : A = B := by
    have ht := midpoint_trace A B
    rw [he] at ht
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg A]
  conv_rhs => rw [hz]
  unfold B
  rw [mul_assoc,Unitary.star_mul_self_of_mem (tensor_unitary hu),mul_one]

end
end
end Sudoku.Compression
