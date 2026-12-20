module

public import Sudoku.DampedTest
public import Sudoku.SymbolPermanent
import Mathlib.Tactic.FieldSimp

/-! # Balance inversion after applying a tensor product of letter maps -/

namespace Sudoku.Compression
@[expose] public section
open Matrix Finset Real Network
open scoped Classical
noncomputable section
variable {m q : ℕ} {γ : ℝ} {ζ : ℂ}

abbrev Grid (m : ℕ) := Fin m → Word m
abbrev Maps (m : ℕ) := Fin m → LetterMap m

def phased (A : Maps m) (z : Cell m → ℂ) : Maps m :=
  fun i ↦ A i * diagonal (fun j ↦ z (i,j))

theorem phased_thin {A : Maps m} (ha : ∀ i, Thin γ (A i))
    {z : Cell m → ℂ} (hz : ∀ e, ‖z e‖ = 1) (i : Fin m) : Thin γ (phased A z i) := by
  apply (ha i).right
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
  have he (j) : z (i,j) * star (z (i,j)) = 1 := by
    rw [Complex.star_def,Complex.mul_conj',hz]
    simp
  simp only [Pi.star_apply,he,diagonal_one]

def raw (A : Maps m) (x : Grid m) (p : Sample m) :=
  ∏ i, tensor (A i) (x i) (fun s ↦ p s i)

def atPhase (A : Maps m) (z : Cell m → ℂ) (x : Grid m) :=
  ∑ p, frequencyWeight z p * raw A x p

def onSkeleton (B : Fin m → WordMap m) (x : Grid m) :=
  ∑ w : Skeleton m, ∏ i, B i (x i) (w.val i).val

theorem phase_product (A : Maps m) (z : Cell m → ℂ) (x : Grid m) :
    atPhase A z x =
      (∏ s, permImage (phased A z) (fun i ↦ x i s)) / ∏ e, z e ^ m := by
  simp only [atPhase,frequencyWeight,prod_div_distrib,div_mul_eq_mul_div,← sum_div,
    profile_monomial,raw,tensor,of_apply,permImage,phased,mul_diagonal,Fintype.prod_sum,
    prod_mul_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [mul_comm]
  exact congrArg (· * _) (prod_comm)

def exchange (m : ℕ) : Grid m ≃ (Symbol m → Tuple m) where
  toFun x s i := x i s
  invFun y i s := y s i
  left_inv _ := rfl
  right_inv _ := rfl

theorem phase_length (A : Maps m) {z : Cell m → ℂ} (hz : ∀ e, ‖z e‖ = 1) :
    lengthSq (atPhase A z) = lengthSq (permImage (phased A z)) ^ (m^2) := by
  rw [lengthSq,← (exchange m).symm.sum_comp]
  have he : ‖∏ e, z e ^ m‖ = 1 := by simp [norm_prod,hz]
  simp only [phase_product,norm_div,he,div_one,norm_prod,← prod_pow]
  have hp := Fintype.prod_sum (fun (_ : Symbol m) (y : Tuple m) ↦
    ‖permImage (phased A z) y‖^2)
  rw [prod_const,card_univ,Fintype.card_fin] at hp
  exact hp.symm

theorem phase_average (A : Maps m) (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) (x : Grid m) :
    onSkeleton (fun i ↦ tensor (A i)) x =
      ((q:ℂ)^(m^2))⁻¹ * ∑ k : Frequencies m q, atPhase A (phase ζ k) x :=
  (weighted_balance hz hq (raw A x)).symm

theorem length_average {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι]
    (f : ι → κ → ℂ) (w : κ → ℂ)
    (hw : ∀ x, w x = (Fintype.card ι : ℂ)⁻¹ * ∑ i, f i x)
    (a b : ℝ) (ha : 0 ≤ a) (h : ∀ i, a * lengthSq (f i) ≤ b) :
    a * lengthSq w ≤ b := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have he (x) : n * ‖w x‖^2 ≤ ∑ i, ‖f i x‖^2 := by
    have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι ↦ (1:ℝ)) (fun i ↦ ‖f i x‖)
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
    rw [hw,norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
    change n * (n⁻¹ ^ 2 * _) ≤ _
    rw [← mul_assoc,show n * n⁻¹^2 = n⁻¹ by field_simp,inv_mul_le_iff₀ hn]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ht
  apply le_of_mul_le_mul_left _ hn
  rw [mul_left_comm,lengthSq,Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ he x) ha).trans
  rw [sum_comm,Finset.mul_sum]
  simpa [n,lengthSq] using sum_le_sum (s := univ) fun i _ ↦ h i

theorem skeleton_length (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q)
    {A : Maps m} (ha : ∀ i, Thin γ (A i)) (a b : ℝ) (ha' : 0 ≤ a)
    (h : ∀ B : Maps m, (∀ i, Thin γ (B i)) → a * lengthSq (permImage B) ≤ b) :
    a^(m^2) * lengthSq (onSkeleton fun i ↦ tensor (A i)) ≤ b^(m^2) := by
  have : NeZero q := ⟨by omega⟩
  have hc : Fintype.card (Frequencies m q) = q^(m^2) := by
    simp [Frequencies,Cell,sq]
  apply length_average (fun k : Frequencies m q ↦ atPhase A (phase ζ k)) _
    (fun x ↦ by rw [hc,Nat.cast_pow,phase_average A hz hq]) _ _ (pow_nonneg ha' _)
  intro k
  have hu (e) : ‖phase ζ k e‖ = 1 := by simp [phase,hz.norm'_eq_one (NeZero.ne q)]
  rw [phase_length _ hu,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha' (sum_nonneg fun _ _ ↦ sq_nonneg _))
    (h _ (phased_thin ha hu)) _

end
end
end Sudoku.Compression
