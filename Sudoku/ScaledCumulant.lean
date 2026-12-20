module

public import Sudoku.ScaledTerms
import Mathlib.Tactic.Ring

/-! # Clearing the remaining denominators in the cumulant calculation -/

namespace Sudoku.Mesh.Formula
@[expose] public section
open Finset
variable {m n : ℕ}

def convolution (u v : ℕ → Formula) (n : ℕ) :=
  total (fun i ↦ num (n.choose i) * u i * v (n-i)) (List.range (n+1))

theorem atX_convolution {u v : ℕ → Formula} {f g : ℕ → ℂ} {a b : ℂ}
    (hu : ∀ i ≤ n, (u i).atX (invSize m) = a * jetScale m ^ i * f i)
    (hv : ∀ i ≤ n, (v i).atX (invSize m) = b * jetScale m ^ i * g i) :
    (convolution u v n).atX (invSize m) = (a*b) * jetScale m ^ n * jetProduct f g n := by
  rw [convolution,atX_total _ _ List.nodup_range,List.toFinset_range,jetProduct,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [atX_mul,atX_mul,atX_num,hu i h,hv _ (Nat.sub_le n i)]
  have he : jetScale m ^ i * jetScale m ^ (n-i) = jetScale m ^ n := by
    rw [← pow_add,Nat.add_sub_of_le h]
  conv_rhs => lhs; rhs; rw [← he]
  ring

/-- Scale by `6^4`: one six per jet, and one for the cubic cumulant. -/
def cumulant (n : ℕ) :=
  let u := jet 0
  let v := jet 1
  let uu := convolution u u
  num 216 * u n + (num 108 * v n - num 18 * uu n) +
    (num 36 * jet 2 n - num 18 * convolution u v n + num 2 * convolution uu u n)

theorem atX_cumulant (hm : 6 ≤ m) (hn : n ≤ 6) :
    (cumulant n).atX (invSize m) = 1296 * jetScale m ^ n *
      jetCumulants (shortJet m 0) (shortJet m 1) (shortJet m 2) n := by
  have hj (r i : ℕ) (hi : i ≤ n) := atX_jet hm (hi.trans hn) r
  have hu (i : ℕ) (hi : i ≤ n) :=
    atX_convolution (n := i) (fun j h ↦ hj 0 j (h.trans hi)) (fun j h ↦ hj 0 j (h.trans hi))
  simp only [cumulant,atX_add,atX_sub,atX_mul,atX_num,atX_jet hm hn,hu n le_rfl,
    atX_convolution (hj 0) (hj 1),atX_convolution hu (hj 0),jetCumulants]
  push_cast
  ring

def unitScale := mono 2 * denom

/-- `1296 * 6!` times the error after the proposed constant and linear
terms, with the common denominator cleared. -/
def residual :=
  num 30 * unitScale.power 2 * cumulant 4 + num 6 * unitScale * cumulant 5 + cumulant 6 -
    num 77760 * unitScale.power 6 * (num 3 + num 25 * mono 1)

theorem atX_residual (hm : 6 ≤ m) :
    residual.atX (invSize m) =
      933120 * invSize m ^ 12 * denom.atX (invSize m) ^ 6 *
        (shortCoeff m 4 + shortCoeff m 5 + shortCoeff m 6 - 1/4 - 25/12 * invSize m) := by
  have he : unitScale.atX (invSize m) = jetScale m := by
    simp [unitScale,jetScale,scale,sq,mul_assoc]
  simp only [residual,atX_sub,atX_add,atX_mul,atX_power,he,atX_num,atX_mono,
    atX_cumulant hm (by decide : 4 ≤ 6),atX_cumulant hm (by decide : 5 ≤ 6),
    atX_cumulant hm le_rfl,shortCoeff,jetScale,scale]
  norm_num [Nat.factorial]
  ring

end
end Sudoku.Mesh.Formula
