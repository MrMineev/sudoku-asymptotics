module

public import Sudoku.UniqueLetters

/-! # The marked phase estimate, including repeated requests

Only letters requested exactly once earn the extra factor. The cost of
the centring error is the modulus of the sum along the marked line.
-/

namespace Sudoku.Network
@[expose] public section
open Finset Real
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {c : Centres m} {H t : ℝ}

def residual (z : Cell m → ℂ) (c : Centres m) (j y : Fin m) :=
  z (j,y) - c j y * ∑ i, z (j,i)

theorem marked_sum (z : Cell m → ℂ) (c : Centres m) {I : Finset (Fin m)}
    (v : Fin m → Fin m) {j : Fin m} (hj : j ∈ I) :
    ∑ i, markedMatrix z c I v i j = residual z c j (v j) := by
  simp [markedMatrix,hj,mul_sub,sum_sub_distrib,residual,mul_comm _ (c j (v j)),mul_sum]

theorem off_bound (hz : ∀ e, ‖z e‖ = 1) (hH : 0 < H) (hc : ∀ i j, m * ‖c i j‖ ≤ H)
    (I : Finset (Fin m)) (v : Fin m → Fin m) (j : Fin m) (hj : j ∈ I)
    (r : Fin m) (hr : r ≠ v j) :
    (m / H) * ‖markedMatrix z c I v r j‖ ≤ 1 := by
  simp only [markedMatrix,Matrix.of_apply,ite_eq_left hj,ite_eq_right hr,
    zero_sub,norm_mul,hz,norm_neg,one_mul]
  rw [div_mul_eq_mul_div,div_le_iff₀ hH,one_mul]
  exact hc j (v j)

def letterFactor (H : ℝ) (z : Cell m → ℂ) (c : Centres m) (a : ℕ) (j y : Fin m) :=
  √(a / (m / H)) + ‖residual z c j y‖ + Plan.variation (permMatrix z) y / (m / H)^2

theorem phase_letters (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hH : exp (9/8) ≤ H) (hc : ∀ i j, m * ‖c i j‖ ≤ H)
    (ht : 0 ≤ t) (hs : t * (m : ℝ)^3 ≤ 1/128)
    (I : Finset (Fin m)) (v : Fin m → Fin m) :
    ‖(markedMatrix z c I v).permanent‖ ≤
      m.factorial * exp (-(t * rectEnergy (permMatrix z))) *
        (H * Plan.constant (1+H) / m)^I.card *
        ∏ j ∈ solos I v, letterFactor H z c I.card j (v j) := by
  have hk : 1 ≤ H := by linarith [add_one_le_exp (9/8)]
  have hp : 0 < H := by linarith
  have hw : 0 < (m : ℝ) / H := by positivity
  have hd : (m : ℝ)/H * exp (9/8) ≤ m := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]; gcongr
  have ha : UnitPhase (permMatrix z) := fun i j ↦ hz (j,i)
  have hl (j y : Fin m) : √(I.card / (m / H)) ≤ letterFactor H z c I.card j y := by
    unfold letterFactor Plan.variation
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  by_cases h : I.Nonempty ∧ (I.card : ℝ) ≤ m/H
  · have hn : (m : ℝ) ≤ (1+H)*(m/H) := by
      rw [← mul_div_assoc,le_div_iff₀ hp]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hb := gain_bound hw (by linarith : 2 ≤ 1+H) hn h.1 h.2
      (fun i j ↦ (ha i j).le.trans (by linarith : 1 ≤ 1+H))
      (marked_replaces hz hc I v) (off_bound hz hp hc I v)
    apply hb.trans
    rw [show Plan.constant (1+H) / (m / H) = H * Plan.constant (1+H) / m by field_simp]
    have he : ∏ j ∈ solos I v, letterGain (m/H) (permMatrix z) (markedMatrix z c I v) I v j =
        ∏ j ∈ solos I v, letterFactor H z c I.card j (v j) := by
      apply prod_congr rfl
      intro j hj
      rw [letterGain,marked_sum z c v (mem_filter.mp hj).1,letterFactor]
    rw [he]
    have hpos := prod_nonneg (s := solos I v)
      (fun j _ ↦ (sqrt_nonneg _).trans (hl j (v j)))
    apply mul_le_mul_of_nonneg_right _ hpos
    exact mul_le_mul_of_nonneg_right (envelope_decay ha hw.le hd ht hs)
      (by unfold Plan.constant; positivity)
  have he : 1 ≤ ∏ j ∈ solos I v, letterFactor H z c I.card j (v j) := by
    apply one_le_prod₀
    intro j hj
    have hi : I.Nonempty := ⟨j,(mem_filter.mp hj).1⟩
    have hu := le_of_not_ge (fun he ↦ h ⟨hi,he⟩)
    apply le_trans _ (hl j (v j))
    rw [Real.one_le_sqrt,le_div_iff₀ hw,one_mul]
    exact hu
  apply (marked_bound_phase hm hz hp.le hc ht hs I v).trans
  apply le_trans _ (le_mul_of_one_le_right (by unfold Plan.constant; positivity) he)
  have hq : 1+H ≤ Plan.constant (1+H) := by unfold Plan.constant; nlinarith
  have hq' : 0 ≤ Plan.constant (1+H) := by linarith
  rw [mul_comm H]
  gcongr

end
end
end Sudoku.Network
