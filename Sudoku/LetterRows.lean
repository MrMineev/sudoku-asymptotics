module

public import Sudoku.LetterPairs

/-! # Row norms for the single-letter and pair recursions -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset Real
noncomputable section
variable {m : ℕ} {I : Finset (Fin m)} {i j : Fin m}

abbrev Table (m : ℕ) := Fin m → Fin m → ℝ

def size (f : Fin m → ℝ) := √(∑ y, f y ^ 2)

def rate (I : Finset (Fin m)) (R : Table m) (k : Fin m) :=
  if k ∈ I then size (R k) else ∑ y, R k y

def bill (I : Finset (Fin m)) (R : Table m) := ∏ k, rate I R k

def scale (R : Table m) (i : Fin m) (f : Fin m → ℝ) : Table m :=
  Function.update R i (fun y ↦ f y * R i y)

def value (R : Table m) (v : Fin m → Fin m) := ∏ k, R k (v k)

variable {R : Table m} {f : Fin m → ℝ}

theorem scale_nn (hR : ∀ k y, 0 ≤ R k y) (i : Fin m) (hf : ∀ y, 0 ≤ f y) :
    ∀ k y, 0 ≤ scale R i f k y := by
  intro k y
  by_cases h : k = i
  · subst k; simpa [scale] using mul_nonneg (hf y) (hR i y)
  · simpa [scale,h] using hR k y

theorem rate_nn (hR : ∀ k y, 0 ≤ R k y) (I : Finset (Fin m)) (k : Fin m) :
    0 ≤ rate I R k := by
  unfold rate
  split
  · exact sqrt_nonneg _
  · exact sum_nonneg fun y _ ↦ hR k y

theorem bill_nn (hR : ∀ k y, 0 ≤ R k y) (I : Finset (Fin m)) :
    0 ≤ bill I R := prod_nonneg fun k _ ↦ rate_nn hR I k

theorem scale_value (R : Table m) (i : Fin m) (f : Fin m → ℝ) (v : Fin m → Fin m) :
    value (scale R i f) v = f (v i) * value R v := by
  unfold value
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun k ↦ R k (v k)) (mem_univ i)]
  simp only [scale,Function.update_self,mul_assoc]
  congr 2
  exact prod_congr rfl fun k hk ↦ by simp [(mem_erase.mp hk).1]

theorem scale_bill (hi : i ∉ I) (R : Table m) (f : Fin m → ℝ) :
    bill I (scale R i f) = (∑ y, f y * R i y) *
      ∏ k ∈ univ.erase i, rate (insert i I) R k := by
  unfold bill
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [rate,hi,scale]
  · exact prod_congr rfl fun k hk ↦ by simp [rate,scale,(mem_erase.mp hk).1]

theorem scale_bound (hi : i ∉ I) (hR : ∀ k y, 0 ≤ R k y) (f : Fin m → ℝ) :
    bill I (scale R i f) ≤ size f * bill (insert i I) R := by
  rw [scale_bill hi,bill,← mul_prod_erase _ _ (mem_univ i),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun k _ ↦ rate_nn hR _ k)
  simpa [rate,size] using Real.sum_mul_le_sqrt_mul_sqrt univ f (R i)

theorem pair_bill (hi : i ∉ I) (hj : j ∈ I) (hR : ∀ k y, 0 ≤ R k y) :
    ∑ y, bill (I.erase j) (scale (scale R i (pin y)) j (pin y)) ≤ bill (insert i I) R := by
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  let T := (univ.erase j).erase i
  let M := ∏ k ∈ T, rate (insert i I) R k
  have hm : 0 ≤ M := prod_nonneg fun k _ ↦ rate_nn hR _ k
  have he (y : Fin m) : bill (I.erase j) (scale (scale R i (pin y)) j (pin y)) =
      R i y * R j y * M := by
    rw [scale_bill (notMem_erase _ _),insert_erase hj,
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨hji.symm,mem_univ i⟩)]
    have ht : ∏ k ∈ T, rate I (scale R i (pin y)) k = M :=
      prod_congr rfl fun k hk ↦ by simp [rate,scale,(mem_erase.mp hk).1]
    rw [ht]
    simp [rate,scale,hi,hji,pin,ite_mul]
    ring
  simp_rw [he]
  rw [← sum_mul,bill,← mul_prod_erase _ _ (mem_univ j),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨hji.symm,mem_univ i⟩),← mul_assoc,mul_comm (rate _ _ j)]
  apply mul_le_mul_of_nonneg_right _ hm
  simpa [rate,size,hj] using Real.sum_mul_le_sqrt_mul_sqrt univ (R i) (R j)

end
end
end Sudoku.Network.Letters
