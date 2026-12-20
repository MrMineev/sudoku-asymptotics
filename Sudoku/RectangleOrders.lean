module

public import Sudoku.RectanglePairs

/-! # Average the unfinished boxes over their internal orders before contraction -/

namespace Sudoku.Rect
@[expose] public section
open Finset Network
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ}

abbrev BoxOrder (m h : ℕ) := Fin h → Equiv.Perm (Fin m)
abbrev ColumnSample (m k h : ℕ) := BoxOrder m h × (Fin k → X m)

def placement (b : Bottom m h) (j : Fin m) : Placement m h :=
  ⟨selected b.val j,(strip_iff _).mp b.property j⟩

def permuted (f : Placement m h) (π : BoxOrder m h) : Placement m h :=
  ⟨fun p ↦ f (p.1,π p.1 p.2),by
    rintro ⟨r,c⟩ ⟨s,d⟩ he
    obtain ⟨rfl,hc⟩ := Prod.mk.inj (f.injective he)
    exact congrArg (Prod.mk r) ((π r).injective hc)⟩

def sampleDensity (f : Placement m h) (z : ColumnSample m k h) :=
  stackDensity (permuted f z.1) z.2

theorem sample_mean (hf : Feasible m k h) (f : Placement m h) :
    𝔼 z : ColumnSample m k h, sampleDensity f z = 1 := by
  let _ : NeZero m := ⟨(Nat.zero_lt_of_lt hf.1).ne'⟩
  have hx : (Fintype.card (X m):ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨xWord (reference m)⟩)).ne'
  rw [← univ_product_univ,expect_product]
  have hs (π : BoxOrder m h) :
      (𝔼 y : Fin k → X m, stackDensity (permuted f π) y) = 1 := by
    rw [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
      sum_stackDensity hf.1.le hf.2.1 hf.2.2 _ (permuted f π).injective,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_mul_cancel₀ (pow_ne_zero _ hx)]
  simp [sampleDensity,hs]

def shuffle (π : Fin m → BoxOrder m h) (r : Fin h) : Equiv.Perm (Cell m) where
  toFun x := (x.1,(π x.1 r).symm x.2)
  invFun x := (x.1,π x.1 r x.2)
  left_inv x := by simp
  right_inv x := by simp

def reorderStrip (π : Fin m → BoxOrder m h) : Equiv.Perm (Bottom m h) where
  toFun b := ⟨fun r ↦ (b.val r).trans (shuffle π r),b.property⟩
  invFun b := ⟨fun r ↦ (b.val r).trans (shuffle π r).symm,b.property⟩
  left_inv b := Subtype.ext (funext fun r ↦ Equiv.ext fun s ↦ (shuffle π r).left_inv (b.val r s))
  right_inv b := Subtype.ext (funext fun r ↦ Equiv.ext fun s ↦ (shuffle π r).right_inv (b.val r s))

def averagedScore (k : ℕ) (b : Bottom m h) :=
  𝔼 s : Fin k → Skeleton m, ∏ j, 𝔼 z, sampleDensity (placement b j) z * testColumn s j z.2

theorem average_orders (k : ℕ) (b : Bottom m h) :
    averagedScore k b = 𝔼 π, fixedScore k (reorderStrip π b).val := by
  unfold fixedScore averagedScore
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro s _
  refine Eq.trans ?_ (prod_mean
    (fun j π ↦ 𝔼 y, stackDensity (permuted (placement b j) π) y * testColumn s j y))
  apply prod_congr rfl
  intro j _
  rw [← univ_product_univ,expect_product]
  rfl

theorem Q_average (m k h : ℕ) [NeZero m] :
    Q m k h = 𝔼 b : Bottom m h, averagedScore k b := by
  rw [Q_fixed]
  simp_rw [average_orders]
  rw [expect_comm]
  have he (π : Fin m → BoxOrder m h) :
      (𝔼 b, fixedScore k (reorderStrip π b).val) = 𝔼 b : Bottom m h, fixedScore k b.val :=
    Fintype.expect_equiv (reorderStrip π) _ _ fun _ ↦ rfl
  simp [he]

end
end
end Sudoku.Rect
