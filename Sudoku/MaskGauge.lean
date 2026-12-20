module

public import Sudoku.JointEnergy
public import Sudoku.Deletion

/-! # A uniform mask window on the whole permanent superlevel set -/

namespace Sudoku.Network.Masking
@[expose] public section
open Real Finset Mesh
open scoped Classical
noncomputable section
variable {m L U : ℕ} {z : Cell m → ℂ} {R : ℝ}

theorem marked_rescale (z : Cell m → ℂ) (a b : Fin m → ℂ) (c : Centres m)
    (I : Finset (Fin m)) (v : Fin m → Fin m) :
    (markedMatrix (rescale z a b) c I v).permanent =
      (markedMatrix z c I v).permanent * (∏ i, a i) * ∏ j, b j := by
  let w : Cell m → ℂ := fun e ↦ markedMatrix z c I v e.2 e.1
  have he : markedMatrix (rescale z a b) c I v = permMatrix (rescale w a b) := by
    ext
    simp only [w,permMatrix,rescale,markedMatrix,Matrix.of_apply]
    ring
  rw [he,permanent_rescale]
  rfl

theorem frequency_rescale (z : Cell m → ℂ) {a b : Fin m → ℂ}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0) :
    atFrequency (rescale z a b) (marginal (rescale z a b)) = atFrequency z (marginal z) := by
  have h₁ := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) ↦ ha i)
  have h₂ := prod_ne_zero_iff.mpr (fun j (_ : j ∈ univ) ↦ hb j)
  have hc : marginal (rescale z a b) = marginal z := by
    funext i j
    simp only [marginal,spike,marked_rescale,permanent_rescale,mul_div_mul_right _ _ h₂,
      mul_div_mul_right _ _ h₁]
  rw [hc]
  funext p x
  rw [frequency_factor,frequency_factor,rescale_denominator]
  have hs (y) : symbolProduct (rescale z a b) (marginal z) p y * response p x y =
      symbolProduct z (marginal z) p y * response p x y *
        (∏ i, a i)^(m^2) * (∏ j, b j)^(m^2) := by
    simp only [symbolProduct,marked_rescale,prod_mul_distrib,prod_const,card_univ,
      Symbol,Fintype.card_fin]
    ring
  simp only [hs,prod_pow,← sum_mul,mul_div_mul_right _ _ (pow_ne_zero _ h₂),
    mul_div_mul_right _ _ (pow_ne_zero _ h₁)]

theorem gauge_distance (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hp : exp (-R) ≤ modulus z) :
    ∃ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) ∧ (∀ j, ‖b j‖ = 1) ∧
      deviation (rescale z a b) ≤ 128 * (R+1) := by
  have hn : ¬ PhaseDistanceAtLeast z (128 * (R+1) * m) := by
    intro hd
    have h := integrand_decay hm hz hd
    rw [modulus_pow hz] at h
    have ht := (pow_le_pow_left₀ (exp_pos _).le hp (m^2)).trans h
    rw [← exp_nat_mul,Nat.cast_pow,exp_le_exp] at ht
    nlinarith [sq_pos_of_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m)]
  unfold PhaseDistanceAtLeast at hn
  push Not at hn
  obtain ⟨a,b,ha,hb,hd⟩ := hn
  refine ⟨fun i ↦ (a i)⁻¹,fun j ↦ (b j)⁻¹,by simp [ha],by simp [hb],?_⟩
  rw [deviation,div_le_iff₀ (by positivity)]
  apply le_trans _ hd.le
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have h : a i * b j ≠ 0 := norm_ne_zero_iff.mp (by simp [ha,hb])
  rw [rescale,mul_assoc,← mul_inv,← div_eq_mul_inv,← div_self h,← sub_div,norm_div,
    norm_mul,ha,hb,one_mul,div_one]

def threshold (R : ℝ) := (2 * cost (exp (-R)) (128 * (R+1)))^4

theorem uniform_window (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hR : 0 ≤ R) (hp : exp (-R) ≤ modulus z) (hl' : 0 < L)
    (hl : threshold R * m ≤ L) (hu : threshold R * U ≤ (m : ℝ)^3) :
    joint (interval m L U) (atFrequency z (marginal z)) ≤
      ‖(permMatrix z).permanent‖^(m^2) * √(2 * (1/2)^L) := by
  obtain ⟨a,b,ha,hb,hd⟩ := gauge_distance (by omega) hz hp
  let w := rescale z a b
  have hw (e) : ‖w e‖ = 1 := by simp [w,rescale,hz,ha,hb]
  have hn : ‖(permMatrix w).permanent‖ = ‖(permMatrix z).permanent‖ := by
    simp [w,permanent_rescale,norm_prod,ha,hb]
  have hc : (2 * cost (exp (-R)) (deviation w))^4 ≤ threshold R := by
    have := cost_nn (exp_pos (-R)) w
    unfold threshold
    apply pow_le_pow_left₀ (by positivity)
    unfold cost columnScale rowScale
    gcongr
  have he : m.factorial * exp (-R) ≤ ‖(permMatrix w).permanent‖ := by
    rwa [hn,mul_comm,← le_div_iff₀ (by positivity)]
  have hs := window_sum hm hw (exp_pos _) (exp_le_one_iff.mpr (by linarith)) he hl'
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans hl)
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans hu)
  rw [← frequency_rescale z (a := a) (b := b)
    (fun i ↦ norm_ne_zero_iff.mp (by simp [ha])) (fun j ↦ norm_ne_zero_iff.mp (by simp [hb]))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [joint_interval,mul_pow,sq_sqrt (by positivity),← hn]
  exact hs

end
end
end Sudoku.Network.Masking
