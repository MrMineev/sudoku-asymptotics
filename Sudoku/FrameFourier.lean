module

public import Sudoku.FramePair
public import Sudoku.Fourier

/-! # Exact Fourier inversion against the frame test

The centres may depend on the frequency. Pair first, remove the
centres, then apply the scalar balance filter to each raw sample.
-/

namespace Sudoku.Network
@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

def frequencyWeight (z : Cell m → ℂ) (r : Sample m) : ℂ :=
  ∏ e, z e ^ profile r e / z e ^ m

def atFrequency (z : Cell m → ℂ) (c : Centres m) : Output m :=
  ∑ r : Sample m, frequencyWeight z r • observation c r

abbrev Frequencies (m q : ℕ) := Cell m → Fin q

def frameFourier (ζ : ℂ) (c : Frequencies m q → Centres m) : Output m :=
  (Fintype.card (Skeleton m) : ℂ)⁻¹ •
    ((q : ℂ) ^ (m^2))⁻¹ • ∑ k, atFrequency (phase ζ k) (c k)

theorem frequency_pair (d : Degree m) (z : Cell m → ℂ) (c : Centres m) :
    pairing d (atFrequency z c) =
      ∑ r : Sample m, frequencyWeight z r * pairing d (observation 0 r) := by
  simp only [atFrequency,map_sum,map_smul,smul_eq_mul,pairing_observation]

theorem weighted_balance (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) (f : Sample m → ℂ) :
    ((q : ℂ) ^ (m^2))⁻¹ * (∑ k : Frequencies m q, ∑ r : Sample m,
      frequencyWeight (phase ζ k) r * f r) =
      ∑ z : Skeleton m, f ((sampleEquiv m).symm z).val := by
  have hn : (q : ℂ) ^ (m^2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have he (r : Sample m) : (∑ k : Frequencies m q, frequencyWeight (phase ζ k) r) =
      if Balance r then (q : ℂ) ^ (m^2) else 0 := by
    simpa only [profile_eq_iff,frequencyWeight,phase] using profile_filter hz hq r
  rw [sum_comm]
  simp only [← sum_mul,he,ite_mul,zero_mul,← sum_filter,← mul_sum,inv_mul_cancel_left₀ hn]
  rw [sum_subtype _ (p := Balance) (by simp) f]
  exact (Equiv.sum_comp (sampleEquiv m).symm (fun r ↦ f r.val)).symm

theorem frameFourier_pair (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q)
    (c : Frequencies m q → Centres m) (d : Degree m) :
    pairing d (frameFourier ζ c) = pairing d (baseline m) := by
  simp only [frameFourier,baseline_eq,map_smul,map_sum,smul_eq_mul,frequency_pair]
  rw [weighted_balance hz hq (fun r ↦ pairing d (observation 0 r))]

theorem degree_fourier_bound (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q)
    (c : Frequencies m q → Centres m) (d : Degree m) :
    ∑ p ∈ masks d, markedEnergy p ≤ ∑ p ∈ masks d, outputEnergy (frameFourier ζ c) p :=
  degree_bound _ _ (frameFourier_pair hz hq c d)

theorem W_fourier (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q)
    (c : Frequencies m q → Centres m) :
    1 + W m ≤ ∑ p, outputEnergy (frameFourier ζ c) p :=
  W_output _ (frameFourier_pair hz hq c)

end
end
end Sudoku.Network
