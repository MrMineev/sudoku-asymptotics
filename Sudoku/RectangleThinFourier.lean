module

public import Sudoku.RectangleSigns
public import Sudoku.SectorSpectrum

/-! # Balance inversion for the transformed injection tensor -/

namespace Sudoku.Rect.ThinStack
@[expose] public section
open Compression Finset Real
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {γ η : ℝ} {ζ : ℂ}

abbrev Grid (m k : ℕ) := Fin k → Word m

def onStack (f : Placement m h) (B : Fin k → WordMap m) (x : Grid m k) :=
  ∑ w : {y : Fin k → X m // Admissible f y}, ∏ i, B i (x i) (w.val i).val

def weighted (f : Placement m h) (A : Maps m k) (z : Array m k) (x : Grid m k) :=
  ∑ a : Draw f k, monomial z (Rect.profile a) / monomial z (Rect.target m k h) *
    ∏ i, tensor (A i) (x i) (Stack.raw a i)

def exchange (m k : ℕ) : Grid m k ≃ (Symbol m → Output m k) where
  toFun x s i := x i s
  invFun y i s := y s i
  left_inv _ := rfl
  right_inv _ := rfl

theorem weighted_product (f : Placement m h) (A : Maps m k) (z : Array m k) (x : Grid m k) :
    weighted f A z x = (multiplicity m k h : ℂ) *
      (∏ s, phaseImage f s z A (exchange m k x s)) / monomial z (Rect.target m k h) := by
  let L : Stack.Inserts m k := fun s i j ↦ A i (x i s) j
  have he (a : Draw f k) :
      (∏ i, tensor (A i) (x i) (Stack.raw a i)) = Stack.evaluate L (Stack.raw a) := by
    simp only [tensor,Matrix.of_apply,Stack.evaluate,L]
    exact prod_comm
  simp only [weighted,he,div_mul_eq_mul_div,← sum_div,Stack.marked_product,draw_card]
  rfl

theorem weighted_length (f : Placement m h) (A : Maps m k) {z : Array m k}
    (hz : ∀ e, ‖z e‖ = 1) :
    lengthSq (weighted f A z) =
      (multiplicity m k h : ℝ)^2 * ∏ s, lengthSq (phaseImage f s z A) := by
  have he : ‖monomial z (Rect.target m k h)‖ = 1 := by simp [monomial,norm_prod,hz]
  rw [lengthSq,← (exchange m k).symm.sum_comp]
  simp only [weighted_product,Equiv.apply_symm_apply,norm_div,he,div_one,norm_mul,
    Complex.norm_natCast,norm_prod,mul_pow,← prod_pow,← Finset.mul_sum]
  exact congrArg (_ * ·) (Fintype.prod_sum
    (fun s (y : Output m k) ↦ ‖phaseImage f s z A y‖^2)).symm

theorem weighted_bound (hb : Budget m γ η) (hk : 0 < k) (hm : k < m) (hg : 1 ≤ m * γ^2)
    (f : Placement m h) {A : Maps m k} (ha : ∀ i, Thin γ (A i))
    {z : Array m k} (hz : ∀ e, ‖z e‖ = 1) :
    Compression.volume m ^ k * lengthSq (weighted f A z) ≤
      (multiplicity m k h : ℝ)^2 * ((m:ℝ)^2 * exp (η*m))^(m^2) := by
  have hv : Compression.volume m ^ k ≤ ((m:ℝ)^k)^(m^2) := by
    rw [pow_right_comm (m:ℝ)]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast (show Fintype.card (X m) ≤ m^(m^2) by
      simpa [Word,Symbol] using Fintype.card_subtype_le (Balanced (m := m)))
  apply (mul_le_mul_of_nonneg_right hv (show 0 ≤ lengthSq (weighted f A z)
    from sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
  rw [weighted_length _ _ hz,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ht := prod_le_prod₀ (s := (univ : Finset (Symbol m)))
    (fun s _ ↦ mul_nonneg (by positivity : 0 ≤ (m:ℝ)^k)
      (show 0 ≤ lengthSq (phaseImage f s z A) from sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun s _ ↦ phase_bound hb hk hm hg f s hz ha)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow] using ht

theorem thin_stack (hb : Budget m γ η) (hk : 0 < k) (hm : k < m) (hg : 1 ≤ m * γ^2)
    (f : Placement m h) {A : Maps m k} (ha : ∀ i, Thin γ (A i)) :
    Compression.volume m ^ k * lengthSq (onStack f fun i ↦ tensor (A i)) ≤
      (multiplicity m k h : ℝ)^2 * ((m:ℝ)^2 * exp (η*m))^(m^2) := by
  let q := m^2+1
  have hq : m^2 < q := Nat.lt_succ_self _
  have : NeZero q := ⟨by omega⟩
  obtain ⟨ζ,hz⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q :=
    ⟨_,Complex.isPrimitiveRoot_exp q (by omega)⟩
  apply length_average (fun w : Index m k → Fin q ↦ weighted f A (Rect.phase ζ w)) _
    _ _ _ (pow_nonneg (Compression.volume_pos _).le _)
  · intro w
    apply weighted_bound hb hk hm hg f ha
    intro e
    simp [Rect.phase,hz.norm'_eq_one (NeZero.ne q)]
  intro x
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact (Stack.filtered hz hq f (fun y ↦ ∏ i, tensor (A i) (x i) (y i))).symm

end
end
end Sudoku.Rect.ThinStack
