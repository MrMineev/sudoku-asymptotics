module

public import Sudoku.CompressedTail
public import Sudoku.MinorAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lifted minor masses when multiple cells use the same frequency -/

namespace Sudoku.Pinning
@[expose] public section
open Finset Network.Masking Mesh Real
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] {m q : ℕ} {ζ : ℂ}

private theorem unit_kernel [NeZero q] (hz : IsPrimitiveRoot ζ q) (m : ℕ) (j : Fin q) :
    kernel (m / 128) (ζ ^ j.val) ≤ 1 := by
  have ht : (ζ ^ j.val).re ≤ 1 :=
    (Complex.re_le_norm _).trans_eq (by simp [hz.norm'_eq_one (NeZero.ne q)])
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr ht))

private theorem wide_all [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 0 < m) (hq : 4*m < q) :
    scalar ζ q (m / 128) ≤ q * (Mesh.mass m * exp 40) := by
  have hp := mass_pos hm
  rcases le_or_gt 100000 m with h|h
  · exact (wide hz h hq).trans (by gcongr; norm_num)
  apply le_trans (b := (q:ℝ))
  · simpa [scalar] using sum_le_sum (s := univ) (fun j _ ↦ unit_kernel hz m j)
  apply le_mul_of_one_le_right (by positivity)
  have he : (2:ℝ)^40 ≤ exp 40 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) 40
    rw [← exp_nat_mul] at ht
    simpa using ht
  have hn : (m:ℝ) < 100000 := by exact_mod_cast h
  rw [mul_comm]
  exact (mass_lower hm).trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)

private theorem tied_pivot [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 0 < m)
    (p : Cell m → J) :
    (∑ w : J → Fin q, damping (phase ζ (w ∘ p))) ≤
      ((q:ℝ)^m)^2 * (scalar ζ q (m/128) ^ rank p * (q:ℝ)^(Fintype.card J - rank p)) := by
  let U (a b : Shifts m q) (w : J → Fin q) := spread (rotate ζ (phase ζ (w ∘ p)) a b)
  apply le_trans (b := ∑ w, ∑ a, ∑ b, U a b w)
  · apply sum_le_sum
    intro w _
    obtain ⟨a,b,h⟩ := pivot_rotation hz hm (w ∘ p)
    have hn (x y) : 0 ≤ U x y w := prod_nonneg fun _ _ ↦ (exp_pos _).le
    exact h.trans ((single_le_sum (fun y _ ↦ hn a y) (mem_univ b)).trans
      (single_le_sum (fun x _ ↦ sum_nonneg fun y _ ↦ hn x y) (mem_univ a)))
  have ht (a b) : ∑ w, U a b w ≤
      scalar ζ q (m/128) ^ rank p * (q:ℝ)^(Fintype.card J - rank p) := by
    let v : Cell m → Fin q := fun e ↦ a e.1 + b e.2
    let g (j : Fin q) := kernel (m/128) (ζ ^ j.val)
    simp only [U,rotate,← phase_shift hz]
    exact compressed_product p (fun e j ↦ g (j + v e))
      (fun _ _ ↦ (exp_pos _).le) (fun _ _ ↦ unit_kernel hz m _)
      (fun e ↦ (Equiv.sum_comp (Equiv.addRight (v e)) g).le)
  rw [sum_comm]
  apply (sum_le_sum fun a _ ↦ sum_comm.trans_le (sum_le_sum fun b _ ↦ ht a b)).trans_eq
  simp [Shifts,sq,mul_assoc]

private theorem tied_tail [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 0 < m)
    (hq : 4*m < q) (p : Cell m → J) :
    (∑ w : J → Fin q, exp (-40 * (m:ℝ)^2) * damping (phase ζ (w ∘ p))) /
        (q:ℝ)^Fintype.card J ≤ Mesh.mass m ^ rank p * exp (2 * log q * m) := by
  have hp := NeZero.pos q
  have hn := mass_pos hm
  have ht : (((q:ℝ)^m)^2) = exp (2 * log q * m) := by
    rw [show 2 * log q * m = 2 * ((m:ℝ) * log q) by ring,
      show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_nat_mul,exp_nat_mul,exp_log (by positivity)]
  have hr : rank p ≤ Fintype.card J := card_le_univ _
  rw [div_le_iff₀ (by positivity),← mul_sum]
  apply (mul_le_mul_of_nonneg_left (tied_pivot hz hm p) (exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ (exp_pos _).le)
      (wide_all hz hm hq) _) (by positivity)) (sq_nonneg _)) (exp_pos _).le).trans
  have hs : exp (-40 * (m:ℝ)^2) * exp ((rank p:ℝ)*40) ≤ 1 := by
    rw [← exp_add,exp_le_one_iff]
    linarith [show (rank p:ℝ) ≤ (m:ℝ)^2 by exact_mod_cast rank_le p]
  rw [ht,mul_pow,mul_pow (Mesh.mass m),← exp_nat_mul,← pow_sub_mul_pow (q:ℝ) hr]
  apply le_trans _ (mul_le_of_le_one_left (by positivity) hs)
  exact le_of_eq (by ring)

theorem compressed_lifted : ∃ B : ℝ, 0 ≤ B ∧ ∀ m q : ℕ, 16*m^2 ≤ q →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ q → 0 < q → ∀ (J : Type) [Fintype J] [DecidableEq J]
      (p : Cell m → J),
      (∑ w : J → Fin q, lifted (phase ζ (w ∘ p)) ^ (m^2)) / (q:ℝ)^Fintype.card J ≤
        Mesh.mass m ^ rank p * exp (allowance B q m) := by
  obtain ⟨B,hB,ht⟩ := compressed_total
  refine ⟨B+1,by positivity,fun m q hq ζ hz hp I _ _ p ↦ ?_⟩
  let _ : NeZero q := ⟨hp.ne'⟩
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · have hr : rank p = 0 := Nat.eq_zero_of_le_zero (by simpa using rank_le p)
    simp [hr,allowance]
  have hn := mass_pos hm
  apply le_trans (b := compressed ζ q p Set.univ +
    (∑ w : I → Fin q, exp (-40 * (m:ℝ)^2) * damping (phase ζ (w ∘ p))) /
      (q:ℝ)^Fintype.card I)
  · rw [compressed,← add_div,← sum_add_distrib]
    simp only [Set.indicator_univ]
    exact div_le_div_of_nonneg_right (sum_le_sum fun w _ ↦ lifted_split (fun e ↦
      by simp [phase,hz.norm'_eq_one hp.ne'])) (by positivity)
  apply (add_le_add (ht m q hm hq ζ hz I p) (tied_tail hz hm (by nlinarith) p)).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : exp (2*log q*m) ≤ exp (allowance B q m) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (Nat.cast_nonneg _))
  apply (add_le_add le_rfl h).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,allowance,allowance]
  linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]

end
end
end Sudoku.Pinning
