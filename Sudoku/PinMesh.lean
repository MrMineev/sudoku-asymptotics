module

public import Sudoku.PinFrequency
public import Sudoku.MinorSum

/-! # Summing pinned frames without spending a fixed fraction of the high-row discount -/

namespace Sudoku.Pinning
@[expose] public section
open Network Masking Mesh Finset Real Filter
open Compression (volume volume_pos)
open scoped Classical
noncomputable section
variable {m k : ℕ} {η : ℝ} {z : Cell m → ℂ} {H : Finset (Fin m)}

def charge (η : ℝ) (m b : ℕ) :=
  2 * (b:ℝ)^2 * m + m + η * (2*b+1) * (m:ℝ)^2

private theorem scalar_charge {b d : ℕ} {D : ℝ} (hu : η ≤ 1/4096)
    (he : m-k = b+d) :
    exp (2 * (b:ℝ)^2 * m) * exp (-((d:ℝ))/2048)^(m^2) *
      exp (m + toll η b d D * (m:ℝ)^2) ≤
      exp (charge η m b) * penalty η m k * exp (excess D)^(m^2) := by
  rw [penalty,he,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add,
    ← exp_add,exp_le_exp,charge,toll]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (d:ℝ) * (m:ℝ)^2)]

theorem pooled_frequency (hm : 0 < m) (hh : 2*H.card ≤ m)
    (hz : ∀ e, ‖z e‖ = 1) (hη : 0 < η) (hu : η ≤ 1/4096)
    (hb : 20 * ((H.card:ℝ)+1) + 50000 ≤ radius η * m) :
    ∃ c : Centres m, ∀ y : Labels m,
      joint (allowed H) (spectrum (weight H y) z c) ≤
        (m.factorial:ℝ)^(m^2) * exp (charge η m H.card) * pool η z := by
  obtain ⟨k,u,v,s⟩ := best_exists H z
  obtain ⟨c,hc⟩ := s.frequency hm hh hz hη (by linarith) hb
  have hk := s.size
  have hkm : k ≤ m := by omega
  let w := block z u v
  have hn : 0 ≤ modulus w := s.pos.le
  have hs : 0 ≤ score H z u v := mul_nonneg (exp_pos _).le hn
  refine ⟨c,fun y ↦ (hc y).trans ?_⟩
  rw [mul_pow _ (score H z u v),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pin_density hm hh)
    (pow_nonneg hs _)) (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_pool η z u v hkm) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (lifted_nn w) (lifted_le (fun e ↦ hz (u e.1,v e.2)))
      (by gcongr : k^2 ≤ m^2)) (exp_pos _).le) (by positivity))
  have ht := scalar_charge (k := k) (m := m) (b := H.card) (d := m-H.card-k)
    (D := decay w) hu (by omega)
  unfold score lifted
  rw [mul_pow,mul_pow (modulus w)]
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (m.factorial:ℝ)^(m^2) * modulus w ^ (m^2) by positivity)) _)
  · unfold w; exact le_of_eq (by ring)
  · unfold w penalty; exact le_of_eq (by ring)

private theorem charge_le {b : ℕ} (hη : 0 < η) (hm : 1 ≤ η * m)
    (hp : 1 ≤ b) (hb : (b:ℝ) ≤ η*m) :
    (m:ℝ) + charge η m b + η * (m:ℝ)^2 ≤ 8 * η * b * (m:ℝ)^2 := by
  have hn : (1:ℝ) ≤ b := by exact_mod_cast hp
  unfold charge
  linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (b:ℝ)*m),
    mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ η*(m:ℝ)^2)]

theorem raw_small (hη : 0 < η) (hu : η ≤ 1/4096) :
    ∀ᶠ m : ℕ in atTop, ∀ b : Fin m → Bool, 1 ≤ (exposed b).card →
      ((exposed b).card:ℝ) ≤ η*m → ((exposed b).card:ℝ) ≤ radius η / 40 * m →
      rawExposed b ≤ exp (16 * η * (exposed b).card * (m:ℝ)^2) := by
  have hr := radius_pos hη
  filter_upwards [pool_mesh hη,count_loss,eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/η)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (100040/radius η))]
    with m ht hc hm hm' hm'' b hp hb hb'
  let H := exposed b
  have h : 0 < m := by omega
  let _ : NeZero m := ⟨h.ne'⟩
  have hh : 2*H.card ≤ m := by
    exact_mod_cast (show 2*((exposed b).card:ℝ) ≤ m by
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) m)])
  have hl : 20 * ((H.card:ℝ)+1) + 50000 ≤ radius η * m := by
    unfold H
    linarith [(div_le_iff₀ hr).mp hm'']
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ((m^4 : ℕ) : ℂ))
  have hz : IsPrimitiveRoot ζ (m^4) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have hq : m^2 < m^4 := Nat.pow_lt_pow_right (by omega) (by decide)
  rw [show 16 * η * ((exposed b).card:ℝ) * (m:ℝ)^2 =
    ((2:ℕ):ℝ) * (8 * η * H.card * (m:ℝ)^2) by unfold H; push_cast; ring,exp_nat_mul]
  apply raw_fourier b hz hq
  intro y
  choose c he using fun f : Frequencies m (m^4) ↦ pooled_frequency h hh
    (z := phase ζ f) (fun e ↦ by simp [phase,hz.norm'_eq_one (by positivity)]) hη hu hl
  have hs : 0 < (skeletonCount m:ℝ) := Nat.cast_pos.mpr (skeleton_pos _)
  refine ⟨c,?_⟩
  rw [div_le_iff₀ hs]
  apply (div_le_div_of_nonneg_right (sum_le_sum fun f _ ↦ he f y) (by positivity)).trans
  rw [← mul_sum,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (ht ζ hz) (by positivity)).trans
  have ha := (mass_skeleton hm).trans hc
  rw [mul_pow] at ha
  apply le_trans (b := ((m.factorial:ℝ)^(m^2) * Mesh.mass m ^ (m^2)) *
    (exp (charge η m H.card) * exp (η * (m:ℝ)^2)))
  · exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right ha (by positivity)).trans
  rw [mul_assoc,← exp_add,← exp_add,mul_comm _ (skeletonCount m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [exp_le_exp,← add_assoc]
  exact charge_le hη ((div_le_iff₀' hη).mp hm') hp hb

end
end
end Sudoku.Pinning
