module

public import Sudoku.SectorSpectrum

/-! # Orthogonal modes on words with zero extension off balance -/

namespace Sudoku.Compression
@[expose] public section
open Network Masking Matrix Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem extend_pair (x y : X m → ℝ) : star (extend x) ⬝ᵥ extend y = ↑(x ⬝ᵥ y) := by
  rw [dotProduct,← Fintype.sum_subtype_add_sum_subtype Balanced]
  simp [extend,Subtype.property,dotProduct]
  exact sum_eq_zero fun i _ ↦ dite_eq_right i.property

theorem herm (m : ℕ) (b : Bool) : (part m b).IsHermitian :=
  (conjTranspose_eq_transpose_of_trivial _).trans (part_symm m b)

def mode (b : Bool) (i : X m) : Vec m := extend ((herm m b).eigenvectorBasis i).ofLp
def rate (b : Bool) (i : X m) := (herm m b).eigenvalues i

theorem basis_pair (b : Bool) (i j : X m) :
    ((herm m b).eigenvectorBasis i).ofLp ⬝ᵥ ((herm m b).eigenvectorBasis j).ofLp =
      if i = j then 1 else 0 := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,eq_comm (a := j)]
    using (herm m b).eigenvectorBasis.inner_eq_ite j i

theorem mode_pair (b : Bool) (i j : X m) :
    star (mode b i) ⬝ᵥ mode b j = if i = j then 1 else 0 := by
  rw [mode,mode,extend_pair,basis_pair]
  split <;> simp

def synth (b : Bool) (f : X m → ℂ) : Vec m := ∑ i, f i • mode b i

def analyse (b : Bool) (x : Vec m) (i : X m) := star (mode b i) ⬝ᵥ x

theorem recover (b : Bool) (f : X m → ℂ) (i : X m) : analyse b (synth b f) i = f i := by
  simp [analyse,synth,dotProduct_sum,dotProduct_smul,mode_pair]

theorem synth_mass (b : Bool) (f : X m → ℂ) : mass (synth b f) = ∑ i, ‖f i‖^2 := by
  have he (i) : star (synth b f) ⬝ᵥ mode b i = star (f i) := by
    rw [star_dotProduct]
    exact congrArg star (recover b f i)
  rw [mass]
  conv_lhs => arg 1; rhs; unfold synth
  simp [dotProduct_sum,dotProduct_smul,he,Complex.mul_conj',← Complex.ofReal_pow]

def project (b : Bool) (s : Finset (X m)) (x : Vec m) :=
  synth b (fun i ↦ if i ∈ s then analyse b x i else 0)

theorem project_pair (b : Bool) (s : Finset (X m)) (x : Vec m) :
    (star x ⬝ᵥ project b s x).re = mass (project b s x) := by
  rw [project,synth_mass,synth,dotProduct_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [dotProduct_smul,smul_eq_mul]
  split
  · rw [mul_comm]
    exact pair_real x _
  simp

theorem analyse_bound (b : Bool) (x : Vec m) : ∑ i, ‖analyse b x i‖^2 ≤ mass x := by
  let y := project b univ x
  have he : mass y = ∑ i, ‖analyse b x i‖^2 := by simp [y,project,synth_mass]
  have hp : (star x ⬝ᵥ y).re = mass y := project_pair b _ _
  have hq : (star y ⬝ᵥ x).re = mass y := by rw [star_dotProduct,Complex.star_def,
    Complex.conj_re,hp]
  have hn : 0 ≤ mass (x - y) := by rw [mass_eq]; positivity
  rw [mass,star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,hp,hq] at hn
  rw [← he]
  unfold mass at *
  linarith

def lifted (m : ℕ) (b : Bool) : WordMap m :=
  .of fun x y ↦ ∑ i : X m, (rate b i : ℂ) * (mode b i x * star (mode b i y))

theorem lifted_apply (b : Bool) (x y : X m) :
    lifted m b x.val y.val = ↑(part m b x y) := by
  have he := congrArg (fun A ↦ A x y) (spectralMap_id (herm m b))
  change spectralMap (herm m b) id x y = _ at he
  rw [← he]
  simp [lifted,spectralMap,rate,mode,extend,x.property,y.property]

theorem lifted_zero (b : Bool) {x : Word m} (hx : ¬ Balanced x) (y : Word m) :
    lifted m b x y = 0 := by simp [lifted,mode,extend,hx]

theorem lifted_mass (b : Bool) (x : Vec m) :
    mass (lifted m b *ᵥ x) = ∑ i, rate b i ^ 2 * ‖analyse b x i‖^2 := by
  have he : lifted m b *ᵥ x = synth b (fun i ↦ (rate b i : ℂ) * analyse b x i) := by
    funext y
    simp only [lifted,mulVec,dotProduct,of_apply,Finset.sum_mul,synth,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,analyse,Pi.star_apply,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  simp [he,synth_mass,mul_pow]

end
end
end Sudoku.Compression
