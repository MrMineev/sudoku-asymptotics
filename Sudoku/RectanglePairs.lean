module

public import Sudoku.RectangleFormula
public import Sudoku.Features
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Pair complete band skeletons with the column words for a fixed last strip -/

namespace Sudoku.Rect
@[expose] public section
open Finset Network
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ}

abbrev Pairs (m k : ℕ) := (Fin k → Skeleton m) × (Fin m → Fin k → X m)

def Agrees (b : Strip m h) (p : Pairs m k) :=
  (∀ j, Admissible (selected b j) (p.2 j)) ∧
    ∀ j i, Orthogonal ((p.1 i).val j) (p.2 j i)

def pairEquiv (b : Strip m h) :
    {p : Pairs m k // Agrees b p} ≃ {a : Top m k // Good a b} where
  toFun p := ⟨fun i j ↦ boxOf (p.property.2 j i),
    fun i ↦ (p.val.1 i).property,p.property.1⟩
  invFun a := ⟨(fun i ↦ ⟨fun j ↦ xWord (a.val i j),a.property.1 i⟩,
    fun j i ↦ yWord (a.val i j)),a.property.2,fun j i ↦ orthogonal_box (a.val i j)⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ Equiv.ext fun _ ↦ rfl)

def testColumn (s : Fin k → Skeleton m) (j : Fin m) (y : Fin k → X m) :=
  ∏ i, (1 + centred ((s i).val j) (y i))

def fixedScore (k : ℕ) (b : Strip m h) :=
  𝔼 s : Fin k → Skeleton m, ∏ j, 𝔼 y, stackDensity (selected b j) y * testColumn s j y

theorem box_scale (m : ℕ) :
    Sudoku.scale m = Fintype.card (X m) / ((m.factorial:ℝ)^m) := by
  have hf : (m.factorial:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  rw [Sudoku.scale,← card_words,Nat.cast_mul,Nat.cast_pow]
  field_simp

theorem pair_scale (m k h : ℕ) :
    ((scale m k h)⁻¹ * Sudoku.scale m ^ k)^m / Fintype.card (Pairs m k) =
      (1:ℝ) / ((bandCount m:ℝ)^k * scale m k h^m) := by
  have hx : (Fintype.card (X m):ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨xWord (reference m)⟩)).ne'
  rw [box_scale,band_count,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  change _ / ((↑(skeletonCount m ^ k * (Fintype.card (X m) ^ k)^m)):ℝ) = _
  push_cast
  rw [mul_pow,div_pow,div_pow,← pow_mul,← pow_mul,← pow_mul,
    show m*(k*m) = m^2*k by ring,mul_pow (skeletonCount m:ℝ),← pow_mul]
  field_simp
  ring

theorem score_eq (k : ℕ) (b : Strip m h) [NeZero m] :
    fixedScore k b = 𝔼 a : Top m k, weight a b := by
  let F (p : Pairs m k) :=
    ∏ j, stackDensity (selected b j) (p.2 j) * testColumn p.1 j (p.2 j)
  have he : fixedScore k b = 𝔼 p, F p := by
    rw [← univ_product_univ,expect_product]
    exact expect_congr rfl fun s _ ↦ prod_mean
      (fun j y ↦ stackDensity (selected b j) y * testColumn s j y)
  have hg (p : Pairs m k) :
      F p = if Agrees b p then ((scale m k h)⁻¹ * Sudoku.scale m ^ k)^m else 0 := by
    simp only [F,stackDensity,testColumn,one_add_centred,prod_mul_distrib,prod_ite_zero,
      mem_univ,forall_const,prod_const,card_univ,Fintype.card_fin,Agrees,mul_pow]
    split_ifs <;> simp_all
  have ht : (Fintype.card (Top m k) : ℝ) ≠ 0 := by
    rw [card_top]
    exact (Nat.cast_pos.mpr (pow_pos (pow_pos (Nat.factorial_pos _) _) _)).ne'
  rw [he]
  simp only [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,hg,weight_eq,
    ← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype,Fintype.card_congr (pairEquiv b)]
  rw [mul_left_comm,← div_eq_inv_mul,pair_scale,mul_left_comm (Fintype.card (Top m k) : ℝ)⁻¹,
    ← mul_div_assoc (Fintype.card (Top m k) : ℝ)⁻¹,inv_mul_cancel₀ ht]

theorem Q_fixed (m k h : ℕ) [NeZero m] : Q m k h = 𝔼 b : Bottom m h, fixedScore k b.val := by
  simp only [Q,score_eq,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,← mul_sum]
  ring

end
end
end Sudoku.Rect
