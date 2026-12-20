module

public import Sudoku.MarkedTable
public import Sudoku.Insertion

/-! # Separate holomorphy of all observables and contraction by scalar duality -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Mesh AnalyticWeights Metric Function Real Filter
open scoped Classical
noncomputable section
variable {m : ℕ} {F : Finset (Cell m)} {u : Cell m → ℂ}

private theorem regular_mark {s : Set ℂ} {w : ℂ → Cell m → ℂ} {c : ℂ → Centres m}
    (hw : ∀ e, DifferentiableOn ℂ (fun a ↦ w a e) s)
    (hc : ∀ i j, DifferentiableOn ℂ (fun a ↦ c a i j) s)
    (I : Finset (Fin m)) (v : Fin m → Fin m) :
    DifferentiableOn ℂ (fun a ↦ (markedMatrix (w a) (c a) I v).permanent) s := by
  apply DifferentiableOn.fun_sum
  intro σ _
  apply DifferentiableOn.fun_finsetProd
  intro i _
  simp only [markedMatrix,Matrix.of_apply]
  apply (hw _).mul
  by_cases hi : i ∈ I
  · simp only [ite_eq_left hi]
    exact (differentiableOn_const _).sub (hc i _)
  simp only [ite_eq_right hi]
  exact differentiableOn_const _

theorem regular_observable (hm : 0 < m) (hg : 10^16 ≤ growth m)
    (hf : F.card < cutoff m) (hu : ∀ e, ‖u e‖ = 1) (p : Mask m) (x : Labels m) :
    regular 1 (radius m) (fun z ↦ observable (freeze F u z) p x) := by
  intro z hz j
  let _ : DecidableEq (Cell m) := fun a b ↦ Classical.propDecidable (a = b)
  have hr : 0 < radius m := by unfold radius growth; positivity
  let w := fun a : ℂ ↦ freeze F u (update z j a)
  let s := ball (1:ℂ) (64 * radius m)
  have hd (e) : DifferentiableOn ℂ (fun a ↦ w a e) s := by
    by_cases he : e ∈ F
    · simp only [w,freeze,he,ite_true]
      exact differentiableOn_const _
    by_cases hj : e = j
    · subst e
      simp only [w,freeze,he,ite_false,update_self]
      exact differentiableOn_id
    simp only [w,freeze,he,ite_false,update_of_ne hj]
    exact differentiableOn_const _
  have hn (a) (ha : a ∈ s) : (permMatrix (w a)).permanent ≠ 0 := by
    apply (exceptions_nonzero hm (show 0 ≤ 64*radius m by positivity) F _ _
      (by linarith [enlarged_cutoff hg hf]) (z := w a)).1
    · intro e he
      simpa [w,freeze,he,dist_eq_norm_sub] using
        (mem_ball.mp ((hz.update_mem (j := j) ha) e)).le
    · intro e he
      simp [w,freeze,he,hu]; norm_num
  have hp : DifferentiableOn ℂ (fun a ↦ (permMatrix (w a)).permanent) s := by
    apply DifferentiableOn.fun_sum
    intro σ _
    apply DifferentiableOn.fun_finsetProd
    exact fun i _ ↦ hd (i,σ i)
  have hc (i y) : DifferentiableOn ℂ (fun a ↦ marginal (w a) i y) s :=
    (regular_mark (c := fun _ ↦ 0) hd (fun _ _ ↦ differentiableOn_const _)
      {i} (fun _ ↦ y)).div hp hn
  apply DifferentiableOn.fun_sum
  intro y _
  apply DifferentiableOn.mul_const
  apply DifferentiableOn.fun_finsetProd
  exact fun t _ ↦ (regular_mark (c := fun a ↦ marginal (w a)) hd hc
    (active p t) (requests y t)).div hp hn

def testOutput (P : Finset (Mask m)) (f g : Output m) :=
  (Fintype.card (Labels m) : ℂ)⁻¹ *
    ∑ j ∈ P ×ˢ (univ : Finset (Labels m)), star (f j.1 j.2) * g j.1 j.2

theorem test_self (P : Finset (Mask m)) (f : Output m) :
    ‖testOutput P f f‖ = joint P f ^ 2 := by
  rw [testOutput,joint_eq,mul_pow,sq_sqrt (by positivity),sq_sqrt
    (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_sum,
    norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]

theorem test_bound (P : Finset (Mask m)) (f g : Output m) :
    ‖testOutput P f g‖ ≤ joint P f * joint P g := by
  rw [testOutput,norm_mul,norm_inv,Complex.norm_natCast,joint_eq,joint_eq,
    mul_mul_mul_comm,← sq,sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_star]
  exact sum_mul_le_sqrt_mul_sqrt _ _ _

theorem test_average (P : Finset (Mask m)) (f : Output m) (ζ : ℂ) :
    testOutput P f (markedAverage m ζ) =
      productAverage ζ (m^4) ((comparisonSet m).indicator
        (insertRatio fun z ↦ testOutput P f (observable z))) := by
  simp only [testOutput,markedAverage,productAverage,← mul_div_assoc,mul_sum]
  rw [← sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  by_cases h : phase ζ k ∈ comparisonSet m
  · simp only [inserted,Set.indicator_of_mem h,insertRatio,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  simp [inserted,h]

def DiscBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ F : Finset (Cell m), F.card < cutoff m →
    ∀ u : Cell m → ℂ, (∀ e, ‖u e‖ = 1) → ∀ z, inside 1 (radius m) z →
      joint (interval m 0 (lower m)) (observable (freeze F u z)) ≤ C

theorem table_of_disc (h : DiscBound) : TableBound := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C * (1 + 2 * exp 2),by positivity,?_⟩
  filter_upwards [h,insertion_bound,growth_large,eventually_ge_atTop 1] with m he hi hg hm ζ hz
  let P := interval m 0 (lower m)
  let f := markedAverage m ζ
  let v := fun z ↦ testOutput P f (observable z)
  have hf : 0 ≤ joint P f := sqrt_nonneg _
  have hv : BoundedInsertion (joint P f * C) v := by
    constructor
    · intro z a b ha hb
      have ho : observable (rescale z a b) = observable z :=
        funext fun p ↦ funext fun x ↦ observable_invariant p x z a b ha hb
      simp only [v,ho]
    intro F hF u hu
    constructor
    · intro z hz' j
      apply DifferentiableOn.const_mul
      apply DifferentiableOn.fun_sum
      intro i _
      exact (regular_observable hm hg.1 hF hu i.1 i.2 z hz' j).const_mul _
    intro z hz'
    exact (test_bound _ _ _).trans (mul_le_mul_of_nonneg_left (he F hF u hu z hz') hf)
  by_cases hp : 0 < joint P f
  · apply le_of_mul_le_mul_left _ hp
    change joint P f * joint P f ≤ _
    rw [← sq,← test_self]
    unfold f
    rw [test_average]
    exact (hi ζ hz _ v (by positivity) hv).trans_eq (by unfold f; ring)
  exact (le_of_not_gt hp).trans (by positivity)

theorem W_of_disc (h : DiscBound) :
    Tendsto (fun m : ℕ ↦ W m / (m:ℝ)^2) atTop (nhds 0) :=
  Compression.W_of_smallTotal (small_of_table (table_of_disc h))

theorem statement_of_disc (h : DiscBound) : SudokuTarget.Statement :=
  statement_of_subquadratic_W (W_of_disc h)

end
end
end Sudoku.Network.Masking
