module

public import Sudoku.SpectralTest

/-! # Pairing tensors through the coefficients of their diagonal polynomials -/

namespace Sudoku.Compression
@[expose] public section
open Mesh Finset Equiv
open scoped Classical
noncomputable section
variable {m : ℕ}

abbrev Tuple (m : ℕ) := Fin m → Fin m
abbrev Profile (m : ℕ) := Fin m → Fin (m+1)

def counts (x : Tuple m) : Profile m := fun j ↦ ⟨multiplicityAt x j,
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩

def coeff (f : Tuple m → ℂ) (p : Profile m) := ∑ x with counts x = p, f x

def evaluate (f : Tuple m → ℂ) (z : Fin m → ℂ) := ∑ x, f x * ∏ i, z (x i)

theorem counts_eq (x y : Tuple m) :
    counts x = counts y ↔ multiplicityAt x = multiplicityAt y := by
  simp only [funext_iff,counts,Fin.mk.injEq]

theorem counts_sum (x : Tuple m) : ∑ i, (counts x i).val = m := by
  simpa [counts,multiplicityAt] using sum_fiberwise univ x (fun _ ↦ 1 : Fin m → ℕ)

theorem profile_prod {R : Type} [CommMonoid R] (x : Tuple m) (z : Fin m → R) :
    ∏ i, z (x i) = ∏ j, z j ^ (counts x j).val := by
  rw [← prod_fiberwise univ x (fun i ↦ z (x i))]
  apply prod_congr rfl
  intro j _
  change _ = z j ^ #{i | x i = j}
  rw [← prod_const]
  exact prod_congr rfl fun i hi ↦ congrArg z (mem_filter.mp hi).2

theorem pair_coeff (f g : Tuple m → ℂ) :
    ∑ σ : Perm (Fin m), ∑ x, f x * g (x ∘ σ) =
    ∑ p : Profile m, (∏ i, ((p i).val.factorial : ℂ)) * coeff f p * coeff g p := by
  rw [sum_comm,← sum_fiberwise univ counts]
  apply sum_congr rfl
  intro p _
  rw [coeff,mul_sum,sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [← (mem_filter.mp hx).2]
  have he : ∑ σ : Perm (Fin m), g (x ∘ σ) = orderFactor x * coeff g (counts x) := by
    calc
      _ = ∑ y, (∑ σ : Perm (Fin m), if x ∘ σ = y then (1:ℂ) else 0) * g y := by
        simp_rw [sum_mul,ite_mul,one_mul,zero_mul]
        rw [sum_comm]
        simp
      _ = _ := by
        simp only [perm_fiber,coeff,counts_eq,sum_filter,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [← mul_sum,he]
  change f x * (orderFactor x * _) = orderFactor x * f x * _
  ring

theorem profile_filter {ζ : ℂ} (hz : IsPrimitiveRoot ζ (m+1)) (x : Tuple m)
    (p : Profile m) :
    (∑ a : Profile m, (∏ i, (ζ ^ (a i).val) ^ (counts x i).val) /
      ∏ i, (ζ ^ (a i).val) ^ (p i).val) =
      if counts x = p then ((m+1 : ℕ) : ℂ)^m else 0 := by
  simp_rw [← prod_div_distrib]
  rw [← Fintype.prod_sum (fun i (j : Fin (m+1)) ↦
    (ζ ^ j.val) ^ (counts x i).val / (ζ ^ j.val) ^ (p i).val)]
  simp_rw [fun i ↦ root_filter hz (counts x i).isLt (p i).isLt]
  simp [prod_ite_zero,funext_iff,Fin.ext_iff]

theorem coeff_bound (f : Tuple m → ℂ) (p : Profile m) (r : Fin m → ℝ)
    (hr : ∀ i, 0 ≤ r i) {B : ℝ}
    (h : ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ = r i) → ‖evaluate f z‖ ≤ B) :
    ‖coeff f p‖ * ∏ i, r i ^ (p i).val ≤ B := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (↑(m+1 : ℕ) : ℂ))
  have hz : IsPrimitiveRoot ζ (m+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  let z := fun (a : Profile m) i ↦ (r i : ℂ) * ζ ^ (a i).val
  let d := fun (a : Profile m) ↦ ∏ i, (ζ ^ (a i).val) ^ (p i).val
  have he : ∑ a, evaluate f (z a) / d a = coeff f p *
      (∏ i, (r i : ℂ) ^ (p i).val) * ((m+1 : ℕ) : ℂ)^m := by
    simp only [evaluate,profile_prod]
    simp only [z,d,mul_pow,prod_mul_distrib,sum_div]
    rw [sum_comm,coeff,sum_mul,sum_mul,sum_filter]
    apply sum_congr rfl
    intro x _
    simp_rw [← mul_assoc, mul_div_assoc (f x * _),← mul_sum,profile_filter hz]
    split <;> simp_all only [mul_zero]
  have hu : ‖ζ‖ = 1 := hz.norm'_eq_one (by omega)
  have ht : ‖∑ a, evaluate f (z a) / d a‖ ≤ ∑ _a : Profile m, B := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro a _
    have hd : ‖d a‖ = 1 := by simp [d,norm_prod,hu]
    rw [norm_div,hd,div_one]
    exact h _ fun i ↦ by simp [z,hu,abs_of_nonneg (hr i)]
  rw [he,norm_mul,norm_mul,norm_prod,norm_pow,Complex.norm_natCast,sum_const,card_univ,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,mul_comm _ B] at ht
  simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr _)] at ht
  exact le_of_mul_le_mul_right ht (by positivity)

end
end
end Sudoku.Compression
