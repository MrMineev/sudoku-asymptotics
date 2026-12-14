module

public import Sudoku.Permanent
public import Sudoku.Reduction
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp

/-! # Fourier inversion for the balance event

The mesh can be arbitrarily fine. Taking more than `m²` points per coordinate
makes congruence of profile entries equivalent to equality.
-/

namespace Sudoku
@[expose] public section
open Finset Filter Topology
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

theorem root_filter (hz : IsPrimitiveRoot ζ q) {a b : ℕ} (ha : a < q) (hb : b < q) :
    (∑ k : Fin q, (ζ ^ k.val) ^ a / (ζ ^ k.val) ^ b) =
      if a = b then (q : ℂ) else 0 := by
  have hn := hz.ne_zero (Nat.ne_of_gt (Nat.zero_le a |>.trans_lt ha))
  by_cases h : a = b
  · subst a
    simp [div_self (pow_ne_zero b (pow_ne_zero _ hn))]
  rw [ite_eq_right h]
  have hr : ζ ^ a / ζ ^ b ≠ 1 := fun h' ↦
    h (hz.pow_inj ha hb ((div_eq_one_iff_eq (pow_ne_zero _ hn)).mp h'))
  calc
    _ = ∑ k : Fin q, (ζ ^ a / ζ ^ b) ^ k.val := by
      apply sum_congr rfl
      intro k _
      rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm k.val a, mul_comm k.val b]
    _ = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (ζ ^ a / ζ ^ b) ^ k), geom_sum_eq hr,
        div_pow, ← pow_mul, ← pow_mul, mul_comm a q, mul_comm b q, pow_mul, pow_mul,
        hz.pow_eq_one]
      simp

theorem profile_filter (hz : IsPrimitiveRoot ζ q) (hq : m ^ 2 < q) (p : Sample m) :
    (∑ k : Cell m → Fin q, ∏ e, (ζ ^ (k e).val) ^ profile p e / (ζ ^ (k e).val) ^ m) =
      if profile p = targetProfile m then (q : ℂ) ^ (m ^ 2) else 0 := by
  have hm := (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans_lt hq
  have hp (e : Cell m) : profile p e < q := by
    apply lt_of_le_of_lt _ hq
    change Fintype.card {s : Symbol m // p s e.1 = e.2} ≤ m ^ 2
    simpa [Symbol] using Fintype.card_subtype_le (fun s : Symbol m ↦ p s e.1 = e.2)
  rw [← Fintype.prod_sum (fun (e : Cell m) (k : Fin q) ↦
    (ζ ^ k.val) ^ profile p e / (ζ ^ k.val) ^ m)]
  simp_rw [fun e ↦ root_filter hz (hp e) hm]
  have he : (∀ e, profile p e = m) ↔ profile p = targetProfile m :=
    ⟨fun h ↦ Finsupp.ext h, fun h e ↦ DFunLike.congr_fun h e⟩
  simp only [prod_ite_zero, mem_univ, forall_const, he, prod_const, card_univ,
    Cell, Fintype.card_prod, Fintype.card_fin, ← sq]

def phase (ζ : ℂ) (k : Cell m → Fin q) (e : Cell m) : ℂ := ζ ^ (k e).val

def integrand (z : Cell m → ℂ) : ℂ :=
  ((permMatrix z).permanent / m.factorial) ^ (m ^ 2) / ∏ e, z e ^ m

theorem balance_inversion (hz : IsPrimitiveRoot ζ q) (hq : m ^ 2 < q) :
    (balanceProb m : ℂ) =
      (∑ k : Cell m → Fin q, integrand (phase ζ k)) / (q : ℂ) ^ (m ^ 2) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hq))
  have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk (z : Cell m → ℂ) : integrand z =
      (∑ p : Sample m, ∏ e, z e ^ profile p e / z e ^ m) / (m.factorial : ℂ) ^ (m ^ 2) := by
    simp only [integrand, div_pow, permanent_power, prod_div_distrib]
    simp only [div_eq_mul_inv, ← sum_mul]
    ring
  simp_rw [hk, phase, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have hu (p : Sample m) := profile_filter hz hq p
  simp only [div_eq_mul_inv] at hu
  simp_rw [hu]
  rw [← sum_filter, sum_const, nsmul_eq_mul, profile_count, balance_prob,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_natCast]
  field_simp

/-- Mesh average of the normalized permanent power at the balance frequency. -/
def fourierBalance (m q : ℕ) : ℂ :=
  let ζ := Complex.exp (2 * Real.pi * Complex.I / q)
  (∑ k : Cell m → Fin q, integrand (phase ζ k)) / (q : ℂ) ^ (m ^ 2)

theorem fourierBalance_eq (hq : m ^ 2 < q) :
    fourierBalance m q = (balanceProb m : ℂ) :=
  (balance_inversion (Complex.isPrimitiveRoot_exp q
    (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hq))) hq).symm

/-- The analytic estimate can be proved on any sufficiently fine mesh. -/
theorem band_iff_fourier (mesh : ℕ → ℕ) (hmesh : ∀ᶠ m in atTop, m ^ 2 < mesh m) :
    BandEstimate ↔ ∃ r : ℕ → ℝ,
      Tendsto (fun m : ℕ ↦ (m : ℝ) * r m) atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, fourierBalance m (mesh m) =
        ((skeletonMain m * Real.exp (exponent m + r m) / (m.factorial : ℝ) ^ (m ^ 2) : ℝ) : ℂ) := by
  unfold BandEstimate
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  apply eventually_congr
  filter_upwards [hmesh] with m h
  have hn : (m.factorial : ℝ) ^ (m ^ 2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [fourierBalance_eq h, balance_prob, Complex.ofReal_inj, div_left_inj₀ hn]

end
end
end Sudoku
