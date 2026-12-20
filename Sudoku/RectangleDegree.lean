module

public import Sudoku.RectangleCompressed
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control from the two degree bounds on the cleared numerator -/

namespace Sudoku.Rect
@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {m k h : ℕ}

def gap (m k h : ℕ) : ℝ := (rowMean m k h : ℝ) / m
def fraction (m h : ℕ) : ℝ := (h:ℝ) / m
def matchingBase (m h : ℕ) :=
  m.descFactorial 6 * (m-1).descFactorial 6 * (volume m h).descFactorial 6
def clearBase (m k h : ℕ) := matchingBase m h * rowMean m k h

theorem gap_bounds (hh : h < m) (hk : k+1 < m) :
    1 ≤ gap m k h ∧ gap m k h ≤ m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hh
  obtain ⟨hl,hu,_⟩ := rowMean_bounds hh hk
  rw [gap,le_div_iff₀ hp,div_le_iff₀ hp,one_mul,← sq]
  exact_mod_cast And.intro hl hu

theorem gap_eq (hh : h < m) (hk : k < m) :
    gap m k h = (m:ℝ) - k - fraction m h := by
  have hp : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gap,rowMean,Nat.cast_sub (hh.le.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < m-k))),
    Nat.cast_mul,Nat.cast_sub hk.le,sub_div,fraction,mul_div_cancel_left₀ _ hp]

theorem volume_large (hm : 12 ≤ m) (hh : h < m) :
    m^3 ≤ 2 * volume m h ∧ 12 ≤ volume m h := by
  have h₂ : 2*m ≤ m^2 := by rw [sq]; gcongr; omega
  have hu : m^2 ≤ 2*(m^2-h) := by omega
  rw [volume,pow_succ',mul_left_comm 2]
  exact ⟨Nat.mul_le_mul_left m hu,hm.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

theorem matchingBase_large (hm : 12 ≤ m) (hh : h < m) :
    m^30 ≤ 2^24 * matchingBase m h := by
  obtain ⟨hv,hl⟩ := volume_large hm hh
  have ha : m^6 ≤ 2^6 * m.descFactorial 6 := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))
    rw [← mul_pow]; gcongr; omega
  have hb : m^6 ≤ 2^6 * (m-1).descFactorial 6 := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))
    rw [← mul_pow]; gcongr; omega
  have hc : (m^3)^6 ≤ 4^6 * (volume m h).descFactorial 6 := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))
    rw [← mul_pow]; gcongr; omega
  calc
    m^30 = m^6 * m^6 * (m^3)^6 := by ring
    _ ≤ 2^6 * m.descFactorial 6 * (2^6 * (m-1).descFactorial 6) *
        (4^6 * (volume m h).descFactorial 6) := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = _ := by unfold matchingBase; ring

theorem clearBase_large (hm : 12 ≤ m) (hh : h < m) (k : ℕ) :
    (m:ℝ)^186 * gap m k h ^ 6 ≤ (2:ℝ)^144 * (clearBase m k h : ℝ)^6 := by
  have hp : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (m:ℝ)^30 ≤ 2^24 * (matchingBase m h : ℝ) := by
    exact_mod_cast matchingBase_large hm hh
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)^30) he 6
  rw [gap,div_pow,clearBase,Nat.cast_mul,mul_pow]
  calc
    _ = ((m:ℝ)^30)^6 * (rowMean m k h : ℝ)^6 := by field_simp
    _ ≤ (2^24 * (matchingBase m h : ℝ))^6 * (rowMean m k h : ℝ)^6 := by gcongr
    _ = _ := by rw [mul_pow,← pow_mul,mul_assoc]

abbrev Polynomial3 := MvPolynomial (Fin 3) ℤ

def point (m k h : ℕ) : Fin 3 → ℂ :=
  ![(m:ℂ), (gap m k h:ℂ), (fraction m h:ℂ)]

def atPoint (m k h : ℕ) : Polynomial3 →+* ℂ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (point m k h)

def LowDegree (p : Polynomial3) : Prop :=
  ∀ e ∈ p.support, e 0 + (e 1 - 6) ≤ 184

theorem monomial_bound (hh : h < m) (hk : k+1 < m) (e : Fin 3 →₀ ℕ)
    (he : e 0 + (e 1 - 6) ≤ 184) :
    ‖∏ i, point m k h i ^ e i‖ ≤ (m:ℝ)^184 * gap m k h ^ 6 := by
  obtain ⟨hd,hu⟩ := gap_bounds hh hk
  have ht : 0 ≤ fraction m h := by unfold fraction; positivity
  have hs : fraction m h ≤ 1 := (div_le_one (by exact_mod_cast Nat.zero_lt_of_lt hh :
    (0:ℝ) < m)).mpr (by exact_mod_cast hh.le)
  have hm : 1 ≤ (m:ℝ) := hd.trans hu
  simp [Fin.prod_univ_succ,point,norm_pow,abs_of_nonneg ht,
    abs_of_nonneg (zero_le_one.trans hd)]
  have hj : gap m k h ^ e 1 ≤ (m:ℝ)^(e 1-6) * gap m k h ^ 6 := by
    refine le_trans (pow_le_pow_right₀ hd (show e 1 ≤ e 1 - 6 + 6 by omega)) ?_
    rw [pow_add]; gcongr
  calc
    _ ≤ (m:ℝ)^e 0 * (((m:ℝ)^(e 1-6) * gap m k h ^ 6) * 1) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hj (pow_le_one₀ ht hs) (by positivity)
        (by positivity)) (by positivity)
    _ = (m:ℝ)^(e 0+(e 1-6)) * gap m k h ^ 6 := by rw [mul_one,pow_add,mul_assoc]
    _ ≤ _ := by gcongr

def mass3 (p : Polynomial3) := ∑ e ∈ p.support, ‖(p.coeff e : ℂ)‖

theorem LowDegree.bound {p : Polynomial3} (hp : LowDegree p)
    (hh : h < m) (hk : k+1 < m) :
    ‖atPoint m k h p‖ ≤ mass3 p * ((m:ℝ)^184 * gap m k h ^ 6) := by
  rw [atPoint,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq',mass3,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e he ↦ ?_)
  rw [norm_mul,Int.coe_castRingHom]
  exact mul_le_mul_of_nonneg_left (monomial_bound hh hk e (hp e he)) (norm_nonneg _)

def Represents (p : Polynomial3) (c : ℕ) :=
  ∀ m k h : ℕ, 12 ≤ m → h < m → k+1 < m →
    atPoint m k h p = (c:ℂ) * (clearBase m k h : ℂ)^6 *
      (logPolynomial (compressedJet m k h) - correction m k h)

theorem compressed_of_degree {p : Polynomial3} {c : ℕ} (hc : 1 ≤ c)
    (hp : LowDegree p) (he : Represents p c) : CompressedEstimate := by
  let C := mass3 p * 2^144
  refine ⟨fun m ↦ C / (m:ℝ)^2,?_,?_⟩
  · have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul C
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    change C * (m:ℝ)⁻¹ = _
    field_simp
  filter_upwards [eventually_ge_atTop 12] with m hm k h hh _ hk
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hg : 0 < gap m k h := zero_lt_one.trans_le (gap_bounds hh hk).1
  have hl := hp.bound hh hk
  rw [he m k h hm hh hk,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_natCast] at hl
  apply (le_div_iff₀ (by positivity : 0 < (m:ℝ)^2)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^184 * gap m k h ^ 6)
  let E := ‖logPolynomial (compressedJet m k h) - correction m k h‖
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  calc
    _ = (m:ℝ)^186 * gap m k h ^ 6 * E := by unfold E; ring
    _ ≤ 2^144 * (clearBase m k h : ℝ)^6 * E :=
      mul_le_mul_of_nonneg_right (clearBase_large hm hh k) (norm_nonneg _)
    _ ≤ 2^144 * (c * (clearBase m k h : ℝ)^6 * E) := by
      rw [← mul_assoc,← mul_assoc]
      gcongr
      exact le_mul_of_one_le_right (by positivity) hc'
    _ ≤ 2^144 * (mass3 p * ((m:ℝ)^184 * gap m k h ^ 6)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by unfold C; ring

end
end
end Sudoku.Rect
