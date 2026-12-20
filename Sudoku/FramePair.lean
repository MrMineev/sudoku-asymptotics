module

public import Sudoku.CentrePositions

/-! # Tensorized centring with a separate test for each degree list -/

namespace Sudoku.Network
@[expose] public section
open Finset SymbolAction
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ}

abbrev Labels (m : ℕ) := Fin m → X m
abbrev Centres (m : ℕ) := Fin m → Fin m → ℂ
abbrev Output (m : ℕ) := Mask m → Labels m → ℂ
abbrev Degree (m : ℕ) := Fin m → Fin (m^2+1)

def masks (d : Degree m) : Finset (Mask m) :=
  Fintype.piFinset fun i ↦ marks m (d i).val

def degrees (p : Mask m) : Degree m :=
  fun i ↦ ⟨(p i).card,Nat.lt_succ_of_le (positions_le _)⟩

theorem masks_eq (d : Degree m) : masks d = univ.filter (fun p ↦ degrees p = d) := by
  ext p
  simp [masks,degrees,funext_iff,Fin.ext_iff]

def original (p : Mask m) (x : Labels m) : ℝ :=
  𝔼 z : Skeleton m, ∏ i, component (p i) (z.val i) (x i)

theorem markedEnergy_eq (p : Mask m) : markedEnergy p = 𝔼 x, original p x ^ 2 := by
  have he : rowTensor (selected (fullRoot m) univ p) = original p := by
    funext x
    simp [rowTensor,selected,original,component]
    rfl
  rw [markedEnergy,he,rms_sq]

def observation (q : Centres m) (r : Sample m) : Output m :=
  fun p x ↦ ∏ i, sample (q i) (p i) (fun s ↦ r s i) (x i)

def pairing (d : Degree m) : Output m →ₗ[ℂ] ℂ where
  toFun f := ∑ p ∈ masks d, ∑ x, (original p x : ℂ) * f p x
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,mul_left_comm a]

theorem pairing_eq (d : Degree m) (f : Output m) :
    pairing d f = ∑ p ∈ masks d, ∑ x, (original p x : ℂ) * f p x := rfl

private theorem observation_prod (d : Degree m) (r : Sample m) (c : Centres m) (z : Skeleton m) :
      ∑ p ∈ masks d, ∑ x : Labels m,
        (∏ i, (component (p i) (z.val i) (x i) : ℂ)) * observation c r p x =
      ∏ i, ∑ S ∈ marks m (d i).val, ∑ j,
        (component S (z.val i) j : ℂ) * sample (c i) S (fun s ↦ r s i) j := by
    simp only [observation,masks,← prod_mul_distrib,prod_univ_sum,
      Fintype.piFinset_univ]

private theorem observation_sum (d : Degree m) (r : Sample m) (c : Centres m) :
      pairing d (observation c r) = (Fintype.card (Skeleton m) : ℂ)⁻¹ *
        ∑ z : Skeleton m, ∑ p ∈ masks d, ∑ x : Labels m,
          (∏ i, (component (p i) (z.val i) (x i) : ℂ)) * observation c r p x := by
    simp only [pairing_eq,original,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
      Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
      Complex.ofReal_prod,mul_assoc,sum_mul,← mul_sum]
    congr 1
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm

theorem pairing_observation (d : Degree m) (q : Centres m) (r : Sample m) :
    pairing d (observation q r) = pairing d (observation 0 r) := by
  rw [observation_sum,observation_sum]
  refine congrArg ((Fintype.card (Skeleton m) : ℂ)⁻¹ * ·) ?_
  apply sum_congr rfl
  intro z _
  rw [observation_prod,observation_prod]
  exact prod_congr rfl fun i _ ↦ sample_pair (q i) (z.val i) (fun s ↦ r s i)
    (Nat.le_of_lt_succ (d i).isLt)

def baseline (m : ℕ) : Output m := fun p x ↦ original p x

theorem baseline_eq (m : ℕ) :
    baseline m = (Fintype.card (Skeleton m) : ℂ)⁻¹ •
      ∑ z : Skeleton m, observation 0 ((sampleEquiv m).symm z).val := by
  funext p x
  have he (z : Skeleton m) :
      observation 0 ((sampleEquiv m).symm z).val p x =
        ∏ i, (component (p i) (z.val i) (x i) : ℂ) :=
    prod_congr rfl fun i _ ↦ sample_zero (p i) (z.val i) (x i)
  simp only [baseline,original,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    Complex.ofReal_prod,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,he]

def outputEnergy (f : Output m) (p : Mask m) := 𝔼 x, ‖f p x‖ ^ 2

theorem degree_bound (d : Degree m) (f : Output m)
    (hf : pairing d f = pairing d (baseline m)) :
    ∑ p ∈ masks d, markedEnergy p ≤ ∑ p ∈ masks d, outputEnergy f p := by
  have h := congrArg Complex.re hf
  simp only [pairing_eq,baseline,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at h
  have hh : 0 ≤ ∑ p ∈ masks d, ∑ x,
      (‖f p x‖^2 + original p x * original p x - 2 * (original p x * (f p x).re)) := by
    apply sum_nonneg
    intro p _
    apply sum_nonneg
    intro x _
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg ((f p x).re - original p x),sq_nonneg (f p x).im]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,h] at hh
  simp only [markedEnergy_eq,outputEnergy,expect_univ,NNRat.smul_def,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [← sq] at hh
  linarith

theorem W_output (f : Output m) (hf : ∀ d, pairing d f = pairing d (baseline m)) :
    1 + W m ≤ ∑ p, outputEnergy f p := by
  apply (W_marked m).trans
  simpa only [masks_eq,sum_fiberwise] using
    sum_le_sum (s := univ) (fun d _ ↦ degree_bound d f (hf d))

end
end
end Sudoku.Network
