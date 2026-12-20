module

public import Sudoku.RectangleLeaves
import Mathlib.Tactic.FieldSimp

/-! # Weighted marked Fourier inversion for partial stacks -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Network SymbolAction Finset
open scoped Classical BigOperators
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ}

abbrev Input (m k : ℕ) := Fin k → Raw m
abbrev Weight (m k : ℕ) := Input m k → ℝ
abbrev Tests (m k : ℕ) := Marks m k → (Fin k → X m) → ℂ
abbrev Centre (m k : ℕ) := Fin k → Fin m → ℂ

def raw {f : Placement m h} (a : Draw f k) : Input m k := fun i s ↦ (a s i).val
def rows (y : Fin k → X m) : Input m k := fun i ↦ (y i).val

def measured (f : Placement m h) (W : Weight m k) (p : Marks m k) (x : Fin k → X m) :=
  𝔼 z : ColumnSample m k h, sampleDensity f z * W (rows z.2) *
    ∏ i, component (p i) (z.2 i) (x i)

def observe (c : Centre m k) (a : Input m k) : Tests m k :=
  fun p x ↦ ∏ i, sample (c i) (p i) (a i) (x i)

def degree (p : Marks m k) : Fin k → Fin (m^2+1) :=
  fun i ↦ ⟨(p i).card,Nat.lt_succ_of_le (positions_le _)⟩

def fibre (d : Fin k → Fin (m^2+1)) : Finset (Marks m k) :=
  Fintype.piFinset fun i ↦ marks m (d i).val

theorem fibre_eq (d : Fin k → Fin (m^2+1)) : fibre d = univ.filter (fun p ↦ degree p = d) := by
  ext p
  simp [fibre,degree,funext_iff,Fin.ext_iff]

def pair (f : Placement m h) (W : Weight m k) (d : Fin k → Fin (m^2+1)) :
    Tests m k →ₗ[ℂ] ℂ where
  toFun F := ∑ p ∈ fibre d, ∑ x, (measured f W p x : ℂ) * F p x
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a F := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,mul_left_comm a]

theorem pair_apply (f : Placement m h) (W : Weight m k) (d : Fin k → Fin (m^2+1)) (F) :
    pair f W d F = ∑ p ∈ fibre d, ∑ x, (measured f W p x : ℂ) * F p x := rfl

theorem centre_free (f : Placement m h) (W : Weight m k) (d : Fin k → Fin (m^2+1))
    (c : Centre m k) (a : Input m k) :
    pair f W d (observe c a) = pair f W d (observe 0 a) := by
  have he (t : Centre m k) : pair f W d (observe t a) =
      (Fintype.card (ColumnSample m k h) : ℂ)⁻¹ * ∑ z : ColumnSample m k h,
        (↑(sampleDensity f z * W (rows z.2)) : ℂ) * ∑ p ∈ fibre d, ∑ x : Fin k → X m,
          (∏ i, (component (p i) (z.2 i) (x i) : ℂ)) * observe t a p x := by
    simp only [pair_apply,measured,expect_univ,NNRat.smul_def,NNRat.cast_inv,
      NNRat.cast_natCast,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_sum,Complex.ofReal_prod,mul_assoc,sum_mul,← mul_sum]
    refine congrArg ((Fintype.card (ColumnSample m k h) : ℂ)⁻¹ * ·) ?_
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  have ht (y : Fin k → X m) (t : Centre m k) :
      ∑ p ∈ fibre d, ∑ x : Fin k → X m,
          (∏ i, (component (p i) (y i) (x i) : ℂ)) * observe t a p x =
      ∏ i, ∑ S ∈ marks m (d i).val, ∑ j,
        (component S (y i) j : ℂ) * sample (t i) S (a i) j := by
    simp only [observe,fibre,← prod_mul_distrib,prod_univ_sum,Fintype.piFinset_univ]
  rw [he,he]
  refine congrArg ((Fintype.card (ColumnSample m k h) : ℂ)⁻¹ * ·) ?_
  apply sum_congr rfl
  intro z _
  rw [ht,ht]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ ↦
    sample_pair (c i) (z.2 i) (a i) (Nat.le_of_lt_succ (d i).isLt))

def atPhase (f : Placement m h) (W : Weight m k) (z : Array m k) (c : Centre m k) :
    Tests m k :=
  ∑ a : Draw f k, (monomial z (Rect.profile a) / monomial z (target m k h) *
    W (raw a)) • observe c (raw a)

def transform (f : Placement m h) (W : Weight m k) (ζ : ℂ)
    (c : (Index m k → Fin q) → Centre m k) : Tests m k :=
  (Fintype.card (BoxOrder m h) : ℂ)⁻¹ • (U m k h : ℂ)⁻¹ •
    ((q : ℂ)^Fintype.card (Index m k))⁻¹ •
      ∑ w, ∑ π, atPhase (permuted f π) W (Rect.phase ζ w) (c w)

theorem filtered (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) (f : Placement m h)
    (g : Input m k → ℂ) :
    ((q : ℂ)^Fintype.card (Index m k))⁻¹ *
      (∑ w : Index m k → Fin q, ∑ a : Draw f k,
        monomial (Rect.phase ζ w) (Rect.profile a) / monomial (Rect.phase ζ w) (target m k h) *
        g (raw a)) =
      ∑ y : {y : Fin k → X m // Admissible f y}, g (rows y.val) := by
  have hn : (q : ℂ) ^ Fintype.card (Index m k) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  rw [sum_comm]
  simp only [← sum_mul,Rect.project hz hq,ite_mul,zero_mul,← sum_filter,← mul_sum,
    inv_mul_cancel_left₀ hn]
  rw [sum_subtype _ (p := BalancedDraw) (by simp)]
  exact Fintype.sum_equiv (stackEquiv f k) _ _ fun _ ↦ rfl

theorem measured_eq (f : Placement m h) (W : Weight m k) :
    (fun p x ↦ (measured f W p x : ℂ)) =
    (Fintype.card (BoxOrder m h) : ℂ)⁻¹ • (U m k h : ℂ)⁻¹ •
      ∑ π, ∑ y : {y : Fin k → X m // Admissible (permuted f π) y},
        (W (rows y.val) : ℂ) • observe 0 (rows y.val) := by
  have := words_nonempty m
  funext p x
  have he (g : Placement m h) :
      (↑(𝔼 y : Fin k → X m, stackDensity g y * W (rows y) *
        ∏ i, component (p i) (y i) (x i)) : ℂ) =
      (U m k h : ℂ)⁻¹ * ∑ y : {y : Fin k → X m // Admissible g y},
        (W (rows y.val) : ℂ) * observe 0 (rows y.val) p x := by
    simp only [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,NNRat.cast_pow,stackDensity,ite_mul,zero_mul,
      ← sum_filter,scale,inv_div,mul_assoc,← mul_sum]
    rw [sum_subtype _ (p := fun y : Fin k → X m ↦ Admissible g y) (F := inferInstance)
      (by simp),div_eq_mul_inv,← mul_assoc,
      ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_sum,Complex.ofReal_prod,observe,rows,Pi.zero_apply,sample_zero]
  unfold measured
  rw [← univ_product_univ,expect_product,expect_univ]
  simp only [NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,sampleDensity,he,
    Pi.smul_apply,smul_eq_mul,Finset.sum_apply,← mul_sum]

theorem pair_transform (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) (f : Placement m h)
    (W : Weight m k) (c : (Index m k → Fin q) → Centre m k) (d : Fin k → Fin (m^2+1)) :
    pair f W d (transform f W ζ c) = pair f W d (fun p x ↦ ↑(measured f W p x)) := by
  rw [measured_eq]
  simp only [transform,atPhase,map_smul,map_sum,smul_eq_mul,centre_free,mul_assoc]
  rw [sum_comm, mul_sum _ _ ((q : ℂ)^Fintype.card (Index m k))⁻¹]
  simp_rw [filtered hz hq _ (fun a ↦ (W a : ℂ) * pair f W d (observe 0 a))]

def massSq (F : Tests m k) (p : Marks m k) := 𝔼 x, ‖F p x‖ ^ 2

theorem degree_bound (f : Placement m h) (W : Weight m k) (d : Fin k → Fin (m^2+1))
    (F : Tests m k) (hf : pair f W d F = pair f W d (fun p x ↦ ↑(measured f W p x))) :
    ∑ p ∈ fibre d, rms (measured f W p)^2 ≤ ∑ p ∈ fibre d, massSq F p := by
  have ht := congrArg Complex.re hf
  simp only [pair_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at ht
  have hh : 0 ≤ ∑ p ∈ fibre d, ∑ x,
      (‖F p x‖^2 + measured f W p x * measured f W p x - 2 * (measured f W p x * (F p x).re)) := by
    apply sum_nonneg
    intro p _
    apply sum_nonneg
    intro x _
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg ((F p x).re - measured f W p x),sq_nonneg (F p x).im]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,ht,← sq] at hh
  simp only [rms_sq,massSq,expect_univ,NNRat.smul_def,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem frame_bound (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) (f : Placement m h)
    (W : Weight m k) (c : (Index m k → Fin q) → Centre m k) (P : Finset (Marks m k))
    (hP : ∀ p ∈ P, ∀ r, degree r = degree p → r ∈ P) :
    ∑ p ∈ P, rms (measured f W p)^2 ≤ ∑ p ∈ P, massSq (transform f W ζ c) p := by
  have hd (p) (hp : p ∈ P) : degree p ∈ P.image degree := mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hd,← sum_fiberwise_of_maps_to hd (massSq _)]
  apply sum_le_sum
  intro d h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  have hh : P.filter (fun r ↦ degree r = degree p) = fibre (degree p) := by
    ext r
    simp [fibre_eq,and_iff_right_of_imp (hP p hp r)]
  rw [hh]
  exact degree_bound f W _ _ (pair_transform hz hq f W c _)

end
end
end Sudoku.Rect.Stack
