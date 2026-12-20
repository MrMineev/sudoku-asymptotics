module

public import Sudoku.Deletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the deletion bound on the product mesh -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m n q : ℕ} {ζ : ℂ} {δ : ℝ}

def average (ζ : ℂ) (q : ℕ) (f : (Cell m → ℂ) → ℝ) :=
  (∑ k : Cell m → Fin q, f (phase ζ k)) / (q : ℝ) ^ (m^2)

def total (ζ : ℂ) (q m : ℕ) := average (m := m) ζ q (fun w ↦ ‖integrand w‖)

def exterior (ζ : ℂ) (q m : ℕ) (δ : ℝ) :=
  average (m := m) ζ q ({w | ¬Close w δ}.indicator (fun w ↦ ‖integrand w‖))

theorem total_nonneg (ζ : ℂ) (q m : ℕ) : 0 ≤ total ζ q m :=
  div_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)

theorem total_le_one [NeZero q] (hz : IsPrimitiveRoot ζ q) (m : ℕ) : total ζ q m ≤ 1 := by
  have h (k : Cell m → Fin q) : ‖integrand (phase ζ k)‖ ≤ 1 := by
    have hu (e) : ‖phase ζ k e‖ = 1 := by simp [phase, hz.norm'_eq_one (NeZero.ne q)]
    rw [modulus_pow hu]
    exact pow_le_one₀ (by unfold modulus; positivity) (modulus_le hu)
  have hq := NeZero.pos q
  rw [total, average, div_le_iff₀ (by positivity)]
  apply (sum_le_sum fun k _ ↦ h k).trans_eq
  simp [show Fintype.card (Cell m) = m^2 by simp [Cell,sq]]

theorem average_restrict [NeZero q] (ζ : ℂ) (p : Cell n → Cell m) (hp : Function.Injective p)
    (f : (Cell n → ℂ) → ℝ) :
    average ζ q (fun z ↦ f (z ∘ p)) = average ζ q f := by
  let F (x : Cell n → Fin q) := f (phase ζ x)
  have h (x : Cell n → Fin q) :
      (∑ k : Cell m → Fin q, F (k ∘ p + x)) = ∑ k : Cell m → Fin q, F (k ∘ p) := by
    let y := Function.extend p x (fun _ ↦ 0)
    have he (k : Cell m → Fin q) : k ∘ p + x = (k + y) ∘ p := by
      funext i
      simp [y, hp.extend_apply]
    simp_rw [he]
    exact Equiv.sum_comp (Equiv.addRight y) (fun k ↦ F (k ∘ p))
  have ht (k : Cell m → Fin q) :
      (∑ x : Cell n → Fin q, F (k ∘ p + x)) = ∑ x, F x :=
    Equiv.sum_comp (Equiv.addLeft (k ∘ p)) F
  have hs := sum_comm (s := (univ : Finset (Cell n → Fin q)))
    (t := (univ : Finset (Cell m → Fin q))) (f := fun x k ↦ F (k ∘ p + x))
  simp_rw [h, ht] at hs
  have he (r : ℕ) : Fintype.card (Cell r → Fin q) = q ^ (r^2) := by
    simp [Cell, sq]
  simp only [sum_const, card_univ, he, nsmul_eq_mul, Nat.cast_pow] at hs
  have hq := NeZero.pos q
  rw [average, average, div_eq_div_iff (by positivity) (by positivity), mul_comm,
    mul_comm _ ((q : ℝ) ^ (m^2))]
  exact hs

theorem exterior_step [NeZero q] (hz : IsPrimitiveRoot ζ q) (hd : 0 ≤ δ) (n : ℕ) :
    exterior ζ q (n+2) (4*δ) ≤ ((n+2 : ℕ) : ℝ)^4 *
      exp (-((n+2 : ℕ) : ℝ)^2 * (δ^2/8)) * total ζ q n := by
  let d := exp (-((n+2 : ℕ) : ℝ)^2 * (δ^2/8))
  let F (p : Cuts n) (z : Cell (n+2) → ℂ) := ‖integrand (z ∘ retain p)‖
  have h (k : Cell (n+2) → Fin q) :
      {w | ¬Close w (4*δ)}.indicator (fun w ↦ ‖integrand w‖) (phase ζ k) ≤
      d * ∑ p, F p (phase ζ k) := by
    by_cases hc : Close (phase ζ k) (4*δ)
    · rw [Set.indicator_of_notMem (by simpa using hc)]
      exact mul_nonneg (exp_pos _).le (sum_nonneg fun _ _ ↦ norm_nonneg _)
    rw [Set.indicator_of_mem (show phase ζ k ∈ {w | ¬Close w (4*δ)} from hc)]
    obtain ⟨p,hp⟩ := deletion (z := phase ζ k)
      (fun e ↦ by simp [phase, hz.norm'_eq_one (NeZero.ne q)]) hd hc
    exact hp.trans (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun u ↦ F u (phase ζ k)) (fun _ _ ↦ norm_nonneg _) (mem_univ p))
      (exp_pos _).le)
  have ht (p : Cuts n) : average ζ q (F p) = total ζ q n :=
    average_restrict ζ (retain p) (retain_injective p) (fun w ↦ ‖integrand w‖)
  have he : (Fintype.card (Cuts n) : ℝ) ≤ ((n+2 : ℕ) : ℝ)^4 := by
    simp only [Cuts, Pair, Fintype.card_prod, Fintype.card_fin]
    rw [show ((n+2 : ℕ) : ℝ)^4 = ↑(((n+2)*(n+2))*((n+2)*(n+2))) by push_cast; ring]
    gcongr <;> omega
  unfold exterior average
  apply (div_le_div_of_nonneg_right (sum_le_sum fun k _ ↦ h k) (by positivity)).trans
  rw [← mul_sum, sum_comm, mul_div_assoc, div_eq_mul_inv, sum_mul]
  have hu (p : Cuts n) : (∑ k : Cell (n+2) → Fin q, F p (phase ζ k)) *
      ((q : ℝ)^((n+2)^2))⁻¹ = total ζ q n := by rw [← div_eq_mul_inv]; exact ht p
  simp_rw [hu]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm d]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (exp_pos _).le)
    (total_nonneg _ _ _)

end
end
end Sudoku.Mesh
