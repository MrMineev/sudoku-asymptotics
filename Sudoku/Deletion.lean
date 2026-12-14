module

public import Sudoku.Spread
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed contraction on deleting two rows and two columns -/

namespace Sudoku.Mesh
@[expose] public section
open Finset Real Matrix
noncomputable section
variable {m n : ℕ} {δ : ℝ}

abbrev Pair (n : ℕ) := Fin (n+2) × Fin (n+1)
abbrev Cuts (n : ℕ) := Pair n × Pair n

def keep (p : Pair n) (i : Fin n) := skip p.1 (skip p.2 i)
def retain (p : Cuts n) (e : Cell n) : Cell (n+2) := (keep p.1 e.1, keep p.2 e.2)

theorem retain_injective (p : Cuts n) : Function.Injective (retain p) := by
  have hs {k : ℕ} (i : Fin (k+1)) : Function.Injective (skip i) :=
    (Equiv.swap 0 i).injective.comp (Fin.succ_injective k)
  have hk (u : Pair n) : Function.Injective (keep u) := (hs _).comp (hs _)
  exact (hk p.1).prodMap (hk p.2)

def modulus (z : Cell m → ℂ) := ‖(permMatrix z).permanent‖ / m.factorial

theorem modulus_le {z : Cell m → ℂ} (hu : ∀ e, ‖z e‖ = 1) : modulus z ≤ 1 := by
  rw [modulus, div_le_iff₀ (by positivity), one_mul, Matrix.permanent]
  apply (norm_sum_le _ _).trans
  simp [norm_prod, permMatrix, hu, Fintype.card_perm]

theorem modulus_pow {z : Cell m → ℂ} (hu : ∀ e, ‖z e‖ = 1) :
    ‖integrand z‖ = modulus z ^ (m^2) := by
  simp [integrand, modulus, norm_prod, norm_pow, hu]

theorem modulus_flip (z : Cell m → ℂ) : modulus (flip z) = modulus z := by
  rw [modulus, show permMatrix (flip z) = (permMatrix z)ᵀ by rfl, permanent_transpose]
  rfl

private theorem pair_exists {i j : Fin (n+1)} (h : i ≠ j) : ∃ l : Fin n, j = skip i l := by
  have hn : Equiv.swap 0 i j ≠ 0 := fun he ↦ h (by
    apply (Equiv.swap 0 i).injective; rw [he, Equiv.swap_apply_right])
  obtain ⟨l,hl⟩ := Fin.exists_succ_eq_of_ne_zero hn
  exact ⟨l, by rw [skip, hl, Equiv.swap_apply_self]⟩

private theorem spread_step {z : Cell (n+2) → ℂ} (hu : ∀ e, ‖z e‖ = 1)
    (hs : Spread z δ) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ p : Cuts n, modulus (z ∘ retain p) ≤ M) :
    modulus z ≤ exp (-(δ^2 / 8)) * M := by
  obtain ⟨j,l,hjl,h⟩ := hs
  obtain ⟨k,rfl⟩ := pair_exists hjl
  let A := permMatrix z
  have ha : UnitPhase A := fun i r ↦ hu (r,i)
  have he (i) : (∑ r, defect A i r j (skip j k)) =
      ∑ r, defect A i (skip i r) j (skip j k) := by
    rw [sum_skip i]
    simp [defect,mul_comm]
  change _ ≤ ∑ i, ∑ r, defect A i r j (skip j k) at h
  simp_rw [he] at h
  let w (i r) := 1 - defect A i (skip i r) j (skip j k) / 8
  have hw : (∑ i, ∑ r, w i r) ≤
      ((n+2 : ℕ) : ℝ) * (n+1 : ℕ) * exp (-(δ^2 / 8)) := by
    simp only [w, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_eq_mul_inv, ← sum_mul]
    have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (-(δ^2/8)))
      (by positivity : (0 : ℝ) ≤ ((n+2 : ℕ) : ℝ) * (n+1 : ℕ))
    simp only [← div_eq_mul_inv]
    push_cast at h hl ⊢
    linarith [mul_nonneg (show (0 : ℝ) ≤ n + 2 by positivity) (sq_nonneg δ)]
  have hf (i r) : ‖(minor (minor A i j) r k).permanent‖ ≤ M * n.factorial :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp (hb ((j,k),(i,r)))
  rw [modulus, div_le_iff₀ (by positivity)]
  apply (swap_bound ha j k).trans
  apply (sum_le_sum fun i _ ↦ sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_left (hf i r)
      (show 0 ≤ w i r by unfold w; linarith [defect_le ha i (skip i r) j (skip j k)])).trans
  simp only [← sum_mul]
  apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ M * n.factorial)).trans_eq
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  ring

theorem deletion {z : Cell (n+2) → ℂ} (hu : ∀ e, ‖z e‖ = 1)
    (hd : 0 ≤ δ) (hn : ¬Close z (4*δ)) :
    ∃ p : Cuts n, ‖integrand z‖ ≤ exp (-((n+2 : ℕ) : ℝ)^2 * (δ^2/8)) *
      ‖integrand (z ∘ retain p)‖ := by
  obtain ⟨p,_,hp⟩ := exists_max_image univ (fun p : Cuts n ↦ modulus (z ∘ retain p)) univ_nonempty
  have hm : 0 ≤ modulus (z ∘ retain p) := by unfold modulus; positivity
  have ht : modulus z ≤ exp (-(δ^2/8)) * modulus (z ∘ retain p) := by
    rcases spread_or_flip (by omega) hu hd hn with h|h
    · exact spread_step hu h hm fun u ↦ hp u (mem_univ _)
    rw [← modulus_flip z]
    apply spread_step (z := flip z) (fun e ↦ hu e.swap) h hm
    intro u
    rw [show flip z ∘ retain u = flip (z ∘ retain u.swap) by rfl, modulus_flip]
    exact hp _ (mem_univ _)
  refine ⟨p,?_⟩
  have hv (e) : ‖(z ∘ retain p) e‖ = 1 := hu _
  rw [modulus_pow hu, modulus_pow hv]
  apply (pow_le_pow_left₀ (by unfold modulus; positivity) ht _).trans
  rw [mul_pow, ← exp_nat_mul, Nat.cast_pow, mul_neg, neg_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hm (modulus_le hv) (by gcongr; omega)) (exp_pos _).le

end
end
end Sudoku.Mesh
