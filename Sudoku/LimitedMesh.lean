module

public import Sudoku.RowLimit

/-! # Rotating linear centres and summing the small-permanent piece -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Real Mesh Filter
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

theorem fixed_rescale (z : Cell m → ℂ) {a b : Fin m → ℂ}
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ j, ‖b j‖ = 1) (c : Centres m) :
    atFrequency (rescale z a b) c = atFrequency z c := by
  have h₁ := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) ↦
    show a i ≠ 0 from norm_ne_zero_iff.mp (by simp [ha]))
  have h₂ := prod_ne_zero_iff.mpr (fun j (_ : j ∈ univ) ↦
    show b j ≠ 0 from norm_ne_zero_iff.mp (by simp [hb]))
  funext p x
  rw [frequency_factor,frequency_factor,rescale_denominator]
  have hs (y) : symbolProduct (rescale z a b) c p y * response p x y =
      symbolProduct z c p y * response p x y *
        (∏ i, a i)^(m^2) * (∏ j, b j)^(m^2) := by
    simp only [symbolProduct,marked_rescale,prod_mul_distrib,prod_const,card_univ,
      Symbol,Fintype.card_fin]
    ring
  simp only [hs,prod_pow,← sum_mul,mul_div_mul_right _ _ (pow_ne_zero _ h₂),
    mul_div_mul_right _ _ (pow_ne_zero _ h₁)]

theorem rect_rescale (z : Cell m → ℂ) {a b : Fin m → ℂ}
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ j, ‖b j‖ = 1) :
    rectEnergy (permMatrix (rescale z a b)) = rectEnergy (permMatrix z) := by
  unfold rectEnergy load
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
    sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  have h : rescale z a b (j,i) * rescale z a b (l,k) -
      rescale z a b (l,i) * rescale z a b (j,k) =
      (z (j,i) * z (l,k) - z (l,i) * z (j,k)) * a j * a l * b i * b k := by
    unfold rescale
    ring
  simp only [defect,permMatrix,Matrix.of_apply,h,norm_mul,ha,hb,mul_one]

theorem near_gauge (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1) :
    ∃ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) ∧ (∀ j, ‖b j‖ = 1) ∧
      deviation (rescale z a b) ≤ 512 * decay z + 1 := by
  have hn : ¬ PhaseDistanceAtLeast z ((512 * decay z + 1) * m) := by
    intro hd
    have he := hd.energy hz
    rw [show (m:ℝ)^2 * ((512 * decay z + 1) * m) =
      rectEnergy (permMatrix z) + (m:ℝ)^3 by unfold decay; field_simp] at he
    linarith [show 0 < (m:ℝ)^3 by positivity]
  unfold PhaseDistanceAtLeast at hn
  push Not at hn
  obtain ⟨a,b,ha,hb,hd⟩ := hn
  refine ⟨fun i ↦ (a i)⁻¹,fun j ↦ (b j)⁻¹,by simp [ha],by simp [hb],?_⟩
  rw [deviation,div_le_iff₀ (by positivity)]
  apply le_trans _ hd.le
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  have h : a i * b j ≠ 0 := norm_ne_zero_iff.mp (by simp [ha,hb])
  rw [rescale,mul_assoc,← mul_inv,← div_eq_mul_inv,← div_self h,← sub_div,norm_div,
    norm_mul,ha,hb,one_mul,div_one]

theorem choose_linear (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1) :
    ∃ c : Centres m, modulus z ≤ exp (-80) → ∀ P : Finset (Mask m), (∀ p ∈ P, limited p) →
      joint P (atFrequency z c) ≤ prefactor m * damping z * exp (2 * (m:ℝ)^2) := by
  obtain ⟨a,b,ha,hb,hd⟩ := near_gauge hm hz
  let w := rescale z a b
  refine ⟨linearCentre w,fun hp P hP ↦ ?_⟩
  have hw (e) : ‖w e‖ = 1 := by simp [w,rescale,hz,ha,hb]
  have he := rect_rescale z ha hb
  have hwp : modulus w ≤ exp (-80) := by
    simpa [w,modulus,permanent_rescale,norm_prod,ha,hb] using hp
  have hwd : deviation w ≤ 512 * decay w + 1 := by
    simpa only [w,decay,he] using hd
  rw [← fixed_rescale z ha hb]
  simpa only [damping,w,he] using limited_joint hm hw hwp hwd hP

theorem limited_piece : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    ∃ c : Frequencies m (m^4) → Centres m, ∀ P : Finset (Mask m), (∀ p ∈ P, limited p) →
      joint P (piece ζ c (large m ζ 80)ᶜ) ≤ exp (-(m : ℝ)^2) := by
  filter_upwards [count_loss,eventually_ge_atTop 100000] with m hc hm ζ hz
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hu (k : Frequencies m (m^4)) (e) : ‖phase ζ k e‖ = 1 := by
    simp [phase,hz.norm'_eq_one (by positivity)]
  choose c h using fun k ↦ choose_linear hm' (hu k)
  refine ⟨c,fun P hP ↦ ?_⟩
  have hp : (0 : ℝ) < skeletonCount m := Nat.cast_pos.mpr (skeleton_pos _)
  have hb : 0 ≤ prefactor m := by unfold prefactor; positivity
  apply (piece_le _ _ _ _).trans
  rw [div_le_iff₀ hp]
  apply le_trans (b := (∑ k : Frequencies m (m^4),
    prefactor m * damping (phase ζ k) * exp (2 * (m:ℝ)^2)) / ((m^4 : ℕ) : ℝ)^(m^2))
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (large m ζ 80)ᶜ)
      (fun _ _ _ ↦ by unfold damping; positivity))
    apply sum_le_sum
    intro k hk
    exact h k (le_of_not_ge fun e ↦ mem_compl.mp hk (mem_filter.mpr ⟨mem_univ _,e⟩)) P hP
  rw [← sum_mul,← mul_sum,mul_div_right_comm,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (damping_average hm hz) hb) (exp_pos _).le).trans
  let G := exp (-20 * (m : ℝ)^2) * exp (14 * (m : ℝ)^2) * exp (2 * (m:ℝ)^2)
  apply le_trans (b := ((m.factorial : ℝ) * Mesh.mass m)^(m^2) * G)
  · unfold prefactor G
    rw [mul_pow]
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right ((mass_skeleton (by omega : 3 ≤ m)).trans hc)
    (by unfold G; positivity)).trans
  rw [mul_assoc,mul_comm (exp (-(m : ℝ)^2))]
  apply mul_le_mul_of_nonneg_left _ hp.le
  unfold G
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm'
  nlinarith

end
end
end Sudoku.Network.Masking
