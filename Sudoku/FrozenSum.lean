module

public import Sudoku.FrozenRatio
import Mathlib.Tactic.Ring

/-! # Exact expansion by sets of far cells

Use two independent assignments. The first supplies far cells and has
uniform dummy coordinates elsewhere. The second supplies near cells
and has the normalized near law even at the sites that are overwritten.
-/

namespace Sudoku.Mesh
@[expose] public section
open Finset AnalyticWeights
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

def farWeight (ζ : ℂ) (m : ℕ) (k : Fin q) :=
  cellWeight ζ m k - nearWeight ζ m k

def mixedWeight (ζ : ℂ) (F : Finset (Cell m)) (e : Cell m) (a : Fin q) :=
  if e ∈ F then farWeight ζ m a else nearWeight ζ m a

def outerWeight (ζ : ℂ) (F : Finset (Cell m)) (e : Cell m) (a : Fin q) :=
  if e ∈ F then farWeight ζ m a else nearMass ζ q m / (q : ℂ)

def freezeSum (ζ : ℂ) (q : ℕ) (F : Finset (Cell m)) (v : (Cell m → ℂ) → ℂ) :=
  ∑ k : Cell m → Fin q, (∏ e, outerWeight ζ F e (k e)) *
    partialAvg (meshPoint ζ) (nearLaw (q := q) ζ m) univ (fun z ↦ v (freeze F (phase ζ k) z)) 1

abbrev frozenSum (ζ : ℂ) (q : ℕ) (F : Finset (Cell m)) :=
  freezeSum ζ q F comparisonRatio

private def mix (F : Finset (Cell m)) (k l : Cell m → Fin q) (e : Cell m) :=
  if e ∈ F then k e else l e

private def swapOutside (F : Finset (Cell m)) :
    ((Cell m → Fin q) × (Cell m → Fin q)) ≃ ((Cell m → Fin q) × (Cell m → Fin q)) where
  toFun t := (mix F t.1 t.2,mix F t.2 t.1)
  invFun t := (mix F t.1 t.2,mix F t.2 t.1)
  left_inv t := by ext e <;> simp [mix] <;> split <;> simp_all
  right_inv t := by ext e <;> simp [mix] <;> split <;> simp_all

theorem freeze_identity [NeZero q] (h : LocalLaw (meshPoint (q := q) ζ) (nearLaw ζ m)
    1 (radius m)) (hn : nearMass ζ q m ≠ 0) (F : Finset (Cell m)) (v : (Cell m → ℂ) → ℂ) :
    freezeSum ζ q F v =
      ∑ k : Cell m → Fin q, (∏ e, mixedWeight ζ F e (k e)) * v (phase ζ k) := by
  let d := fun e : Cell m ↦ fun a : Fin q ↦ if e ∈ F then nearLaw ζ m a else (q : ℂ)⁻¹
  have hd (e) : ∑ a, d e a = 1 := by
    by_cases he : e ∈ F
    · simpa [d,he] using h.mass
    simp [d,he,NeZero.ne q]
  have hd' : (∑ l : Cell m → Fin q, ∏ e, d e (l e)) = 1 := by
    rw [← Fintype.prod_sum d]
    simp [hd]
  let g := fun t : (Cell m → Fin q) × (Cell m → Fin q) ↦
    (∏ e, mixedWeight ζ F e (t.1 e)) * v (phase ζ t.1) * ∏ e, d e (t.2 e)
  have he := (swapOutside F).sum_comp g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  apply Eq.trans _ (he.trans _)
  · unfold freezeSum partialAvg
    simp only [mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr (by ext; simp)
    intro l _
    have hp : (∏ e, outerWeight ζ F e (k e)) * (∏ e, nearLaw ζ m (l e)) =
        (∏ e, mixedWeight ζ F e (mix F k l e)) * ∏ e, d e (mix F l k e) := by
      rw [← prod_mul_distrib,← prod_mul_distrib]
      apply prod_congr rfl
      intro e _
      by_cases he' : e ∈ F
      · simp [outerWeight,mixedWeight,mix,d,he']
      simp only [outerWeight,mixedWeight,mix,d,he',ite_false,nearLaw]
      field_simp
    have hf : freeze F (phase ζ k) (fixCells (meshPoint ζ) univ l 1) = phase ζ (mix F k l) := by
      funext e
      by_cases he' : e ∈ F <;> simp [freeze,fixCells,phase,mix,meshPoint,he']
    rw [← mul_assoc,hp,hf]
    exact mul_right_comm _ _ _
  apply sum_congr rfl
  intro k _
  simp only [g,← mul_sum,hd',mul_one]

theorem frozen_identity [NeZero q] (h : LocalLaw (meshPoint (q := q) ζ) (nearLaw ζ m)
    1 (radius m)) (hn : nearMass ζ q m ≠ 0) (F : Finset (Cell m)) :
    frozenSum ζ q F =
      ∑ k : Cell m → Fin q, (∏ e, mixedWeight ζ F e (k e)) * comparisonRatio (phase ζ k) :=
  freeze_identity h hn F comparisonRatio

private theorem mixed_partition (ζ : ℂ) (v : (Cell m → ℂ) → ℂ) (k : Cell m → Fin q) :
    (∑ F : Finset (Cell m), if F.card < cutoff m then
      (∏ e, mixedWeight ζ F e (k e)) * v (phase ζ k) else 0) =
    (rawRegion m).indicator v (phase ζ k) * ∏ e, cellWeight ζ m (k e) := by
  let B := univ.filter fun e ↦ radius m ≤ ‖meshPoint ζ (k e) - 1‖
  have hb (e) : e ∈ B ↔ radius m ≤ ‖meshPoint ζ (k e) - 1‖ := by simp [B]
  have hr : phase ζ k ∈ rawRegion m ↔ B.card < cutoff m := by
    simp only [rawRegion,outliers,Set.mem_compl_iff,Set.mem_ofPred_eq,not_le]
    apply Iff.of_eq
    congr 2
  have he (e) : mixedWeight ζ B e (k e) = cellWeight ζ m (k e) := by
    simp only [mixedWeight,farWeight,nearWeight,hb]
    split <;> simp
  rw [sum_eq_single B]
  · by_cases h : B.card < cutoff m
    · simp only [he,ite_eq_left h,Set.indicator_of_mem (hr.mpr h),mul_comm]
    simp only [ite_eq_right h,Set.indicator_of_notMem (mt hr.mp h),zero_mul]
  · intro F _ hF
    have hx : ∃ e, ¬(e ∈ F ↔ e ∈ B) := by
      by_contra! ht
      exact hF (Finset.ext ht)
    obtain ⟨e,he'⟩ := hx
    have hz : mixedWeight ζ F e (k e) = 0 := by
      by_cases h : e ∈ F
      · have hn : e ∉ B := fun ht ↦ he' (iff_of_true h ht)
        simp [mixedWeight,h,farWeight,nearWeight,mt (hb e).mpr hn]
      have hy : e ∈ B := by_contra fun ht ↦ he' (iff_of_false h ht)
      simp [mixedWeight,h,nearWeight,(hb e).mp hy]
    rw [prod_eq_zero (mem_univ e) hz,zero_mul,ite_self]
  simp

theorem freeze_expansion [NeZero q] (h : LocalLaw (meshPoint (q := q) ζ) (nearLaw ζ m)
    1 (radius m)) (hn : nearMass ζ q m ≠ 0) (v : (Cell m → ℂ) → ℂ) :
    productAverage ζ q ((rawRegion m).indicator v) =
      ∑ F : Finset (Cell m), if F.card < cutoff m then freezeSum ζ q F v else 0 := by
  simp_rw [freeze_identity h hn,ite_sum_zero]
  rw [sum_comm]
  simp_rw [mixed_partition,cellWeight,prod_div_distrib,prod_const,card_univ,
    show Fintype.card (Cell m) = m^2 by simp [Cell,sq],← mul_div_assoc,← sum_div]
  rfl

theorem frozen_expansion [NeZero q] (h : LocalLaw (meshPoint (q := q) ζ) (nearLaw ζ m)
    1 (radius m)) (hn : nearMass ζ q m ≠ 0) :
    productAverage ζ q ((rawRegion m).indicator comparisonRatio) =
      ∑ F : Finset (Cell m), if F.card < cutoff m then frozenSum ζ q F else 0 :=
  freeze_expansion h hn comparisonRatio

end
end
end Sudoku.Mesh
