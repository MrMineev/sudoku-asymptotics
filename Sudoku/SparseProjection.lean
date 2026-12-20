module

public import Sudoku.MatrixAverage

/-! # Sparse projections commute with invariant averages -/

namespace Sudoku.Compression
@[expose] public section
open Matrix Finset
open scoped Classical
noncomputable section
variable {m r s : ℕ} {A : WordMap m}

def cut (m r s : ℕ) : WordMap m := diagonal fun x ↦ if Sparse r s x then 1 else 0

theorem cut_star (m r s : ℕ) : star (cut m r s) = cut m r s := by
  simp [cut,star_eq_conjTranspose,diagonal_conjTranspose,Pi.star_def]

theorem cut_square (m r s : ℕ) : cut m r s * cut m r s = cut m r s := by
  unfold cut
  rw [diagonal_mul_diagonal]
  congr 1
  funext x
  split <;> simp

theorem tensor_cut (U : LetterMap m) (r s : ℕ) :
    tensor U * cut m r s = restricted r s U := by
  ext x y
  simp [cut,mul_diagonal,restricted]

def Invariant (A : WordMap m) : Prop :=
  ∀ U ∈ unitaryGroup (Fin m) ℂ, tensor U * A = A * tensor U

theorem Invariant.tensor_comm (ha : Invariant A) (U : LetterMap m) :
    tensor U * A = A * tensor U := by
  ext x y
  let p := fun (x y : Word m) ↦ ∏ i, (MvPolynomial.X (x i,y i) : Poly (Fin m))
  let q := ∑ z, p x z * MvPolynomial.C (A z y) - ∑ z, MvPolynomial.C (A x z) * p z y
  have he (B : LetterMap m) : value q B = (tensor B * A) x y - (A * tensor B) x y := by
    simp [q,p,value,Matrix.mul_apply,tensor]
  apply sub_eq_zero.mp
  rw [← he]
  exact unitary_identity _ (fun B hb ↦ by rw [he,ha B hb,sub_self]) U

theorem Invariant.cut_comm (ha : Invariant A) (r s : ℕ) : cut m r s * A = A * cut m r s := by
  let d := fun a : Fin m ↦ if r ≤ a.val then (2:ℂ) else 1
  let n := fun x : Word m ↦ #{i | r ≤ (x i).val}
  have he : tensor (diagonal d) = diagonal fun x ↦ (2:ℂ) ^ n x := by
    ext x y
    simp only [tensor,of_apply,diagonal_apply,Fintype.prod_ite_zero,← funext_iff]
    congr 1
    simp [d,n,prod_ite]
  ext x y
  have h := congrArg (fun M : WordMap m ↦ M x y) (ha.tensor_comm (diagonal d))
  simp only [he,diagonal_mul,mul_diagonal] at h
  rw [cut,diagonal_mul,mul_diagonal]
  by_cases hx : A x y = 0
  · simp [hx]
  rw [mul_comm (A x y)] at h
  have hp := mul_right_cancel₀ hx h
  have hp' : (2:ℝ)^n x = 2^n y := by exact_mod_cast hp
  have hn := (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective hp'
  have hi : Sparse r s x ↔ Sparse r s y := by
    change n x ≤ s ↔ n y ≤ s
    rw [hn]
  simp only [hi,mul_comm]

theorem average_hermitian (ha : A ∈ averages (cut m r s)) : A.IsHermitian := by
  apply average_rule ha (s := {B | star B = B})
  · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  · intro B hb D hd c e _ _ _
    change star B = B at hb
    change star D = D at hd
    change star _ = _
    rw [star_add,star_smul,star_smul,star_trivial c,star_trivial e,hb,hd]
  intro U _
  change star _ = _
  rw [star_mul,star_mul,star_star,cut_star,mul_assoc]

def form (A : WordMap m) (x : Word m → ℂ) : ℝ := (star x ⬝ᵥ (A *ᵥ x)).re

theorem form_average {P : WordMap m} (ha : A ∈ averages P)
    {ι : Type} [Fintype ι] (v : ι → Word m → ℂ) {c : ℝ}
    (h : ∀ U ∈ unitaryGroup (Fin m) ℂ, c ≤ ∑ i, form (tensor U * P * star (tensor U)) (v i)) :
    c ≤ ∑ i, form A (v i) := by
  apply average_rule ha (s := {B | c ≤ ∑ i, form B (v i)}) _ _ h
  · apply isClosed_le continuous_const
    unfold form mulVec dotProduct
    fun_prop
  intro B hb D hd a b ha' hb' hab
  change c ≤ ∑ i, form B (v i) at hb
  change c ≤ ∑ i, form D (v i) at hd
  change c ≤ ∑ i, form _ (v i)
  simp only [form,add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul,sum_add_distrib,← mul_sum]
  unfold form at hb hd
  nlinarith [mul_le_mul_of_nonneg_left hb ha',mul_le_mul_of_nonneg_left hd hb',
    congrArg (· * c) hab]

end
end
end Sudoku.Compression
