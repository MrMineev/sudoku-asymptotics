module

public import Sudoku.CompressedMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform absolute tails on meshes with arbitrary variable identifications -/

namespace Sudoku.Mesh
@[expose] public section
open Real Filter Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] {m q : ℕ} {ζ : ℂ}

private theorem rounding_error (hm : 10^12 ≤ m) (hq : 16*m^2 ≤ q) :
    6 * (tolerance + 16 / q) ≤ (1 / 10000000000 : ℝ) ^ 2 := by
  have hmR : (10 : ℝ)^12 ≤ m := by exact_mod_cast hm
  have he : (16 : ℝ)*m^2 ≤ q := by exact_mod_cast hq
  have ht : (10 : ℝ)^24 ≤ q := by nlinarith
  have hp : 0 < (q:ℝ) := by linarith
  unfold tolerance
  field_simp; linarith

theorem compressed_split [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 10^12 ≤ m)
    (hq : 16*m^2 ≤ q) {ρ : ℝ} (hr : 0 ≤ ρ) (ht : log m + 1 ≤ tilt m ρ)
    (p : Cell m → J) (K : ℕ) :
    compressed ζ q p {z | Many ρ K z} ≤ compressed ζ q p {z | ¬Close z tolerance} +
      mass m ^ rank p * exp (allowance 401000000000 q m - K * tilt m ρ) := by
  apply le_trans _ (add_le_add le_rfl (compressed_close hz (by omega) hr hq
    (rounding_error hm hq) ht p K))
  unfold compressed
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w _
  by_cases h : Close (phase ζ (w ∘ p)) tolerance <;>
    by_cases hl : Many ρ K (phase ζ (w ∘ p)) <;> simp [h,hl]

theorem compressed_total : ∃ B : ℝ, 0 ≤ B ∧ ∀ m q : ℕ, 0 < m → 16*m^2 ≤ q →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ q → ∀ (J : Type) [Fintype J] [DecidableEq J] (p : Cell m → J),
      compressed ζ q p Set.univ ≤ mass m ^ rank p * exp (allowance B q m) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (deletion_cost.and (log_small (by norm_num : (0 : ℝ) < 1/256)))
  let B := 10^25 + 3 * (M : ℝ)^2
  have hb : 401000000002 ≤ B := by unfold B; linarith [sq_nonneg (M : ℝ)]
  refine ⟨B,by linarith,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro q hm hq ζ hz I _ _ p
    have hqp : 0 < q := lt_of_lt_of_le (by positivity) hq
    let _ : NeZero q := ⟨hqp.ne'⟩
    have hl := log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hqp)
    have hp := mass_pos hm
    by_cases hs : m < M ∨ m < 10^12
    · apply (compressed_le_one hz p).trans
      have ht : 1 ≤ mass m ^ (m^2) * exp ((m : ℝ)^2 * log (3*m)) := by
        have hu := one_le_pow₀ (mass_lower hm) (n := m^2)
        rw [mul_comm,mul_pow] at hu
        rw [← Nat.cast_pow,exp_nat_mul,exp_log (by positivity)]
        exact hu
      apply ht.trans
      apply mul_le_mul (pow_le_pow_of_le_one hp.le (Rect.mass_unit _) (rank_le p))
        _ (exp_pos _).le (by positivity)
      rw [exp_le_exp,allowance,sq,mul_assoc,mul_comm (m : ℝ)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < 3*m)) (Nat.cast_nonneg (α := ℝ) m)
      rcases hs with hs|hs
      · have hu : (m : ℝ) < M := by exact_mod_cast hs
        unfold B; nlinarith
      · have hu : (m : ℝ) < 10^12 := by exact_mod_cast hs
        unfold B; nlinarith [sq_nonneg (M : ℝ)]
    push Not at hs
    obtain ⟨n,rfl⟩ : ∃ n, m = n + 2 := ⟨m-2,by omega⟩
    obtain ⟨hc,ht⟩ := hM _ hs.1
    have hn : 16*n^2 ≤ q := by apply le_trans _ hq; gcongr; omega
    have hh := compressed_step hz p (ih n (by omega) q (by omega) hn ζ hz I)
      (by omega) (hc n rfl)
    have hmR : (10:ℝ)^12 ≤ ↑(n+2 : ℕ) := by exact_mod_cast hs.2
    have he := compressed_split hz hs.2 hq (by norm_num : (0:ℝ) ≤ 1)
      (by unfold tilt; linarith) p 0
    rw [show {z : Cell (n+2) → ℂ | Many 1 0 z} = Set.univ from
      Set.eq_univ_of_forall fun _ _ _ _ _ ↦ Nat.zero_le _,Nat.cast_zero,zero_mul,sub_zero] at he
    apply he.trans
    apply (add_le_add hh le_rfl).trans
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hu : allowance 401000000000 q (n+2) ≤ allowance B q (n+2) - 1 := by
      unfold allowance
      linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (n+2))]
    have hv : -((n+2 : ℕ) : ℝ)^2 * gain / 2 + allowance B q n ≤ allowance B q (n+2) - 1 := by
      unfold allowance
      push_cast
      linarith [mul_nonneg (sq_nonneg ((n : ℝ) + 2)) gain_pos.le]
    apply (add_le_add (exp_le_exp.mpr hv) (exp_le_exp.mpr hu)).trans
    rw [← two_mul,exp_sub,← mul_div_assoc,div_le_iff₀ (exp_pos _),mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

theorem compressed_tail : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, 16*m^2 ≤ q →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ q → ∀ (J : Type) [Fintype J] [DecidableEq J] (p : Cell m → J)
    (ρ : ℝ) (K : ℕ), 0 ≤ ρ → log m + 1 ≤ tilt m ρ →
    compressed ζ q p {z | Many ρ K z} ≤ mass m ^ rank p *
      exp (allowance B q m - min ((m:ℝ)^2 * gain / 2) (K * tilt m ρ)) := by
  obtain ⟨B,hB,h⟩ := compressed_total
  refine ⟨B + 401000000001,by positivity,?_⟩
  filter_upwards [deletion_cost,eventually_ge_atTop (10^12)] with m hc hm q hq ζ hz I _ _ p ρ K hr ht
  obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  have hqp : 0 < q := lt_of_lt_of_le (by positivity) hq
  let _ : NeZero q := ⟨hqp.ne'⟩
  have hl := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hqp)
  have hn : 16*n^2 ≤ q := by apply le_trans _ hq; gcongr; omega
  have hh := compressed_step hz p (h n q (by omega) hn ζ hz I) (by omega) (hc n rfl)
  apply (compressed_split hz hm hq hr ht p K).trans
  apply (add_le_add hh le_rfl).trans
  rw [← mul_add]
  have hp := mass_pos (show 0 < n+2 by omega)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let a := ((n+2:ℕ):ℝ)^2 * gain / 2
  let b := K * tilt (n+2) ρ
  let t := allowance (B + 401000000001) q (n+2) - min a b
  have hu : allowance 401000000000 q (n+2) - b ≤ t-1 := by
    unfold t allowance
    linarith [min_le_right a b,mul_nonneg hB (Nat.cast_nonneg (α := ℝ) (n+2)),
      show (1:ℝ) ≤ ↑(n+2:ℕ) by exact_mod_cast (by omega : 1 ≤ n+2)]
  have hv : -((n+2:ℕ):ℝ)^2 * gain / 2 + allowance B q n ≤ t-1 := by
    have he := min_le_left a b
    unfold a at he
    unfold t a allowance
    push_cast at he ⊢
    linarith
  apply (add_le_add (exp_le_exp.mpr hv) (exp_le_exp.mpr hu)).trans
  rw [← two_mul,exp_sub,← mul_div_assoc,div_le_iff₀ (exp_pos _),mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

end
end
end Sudoku.Mesh
