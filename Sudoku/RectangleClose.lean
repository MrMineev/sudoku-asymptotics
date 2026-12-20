module

public import Sudoku.RectangleWindowMinor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Close the intermediate window for all partial stacks -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Filter Real Network Network.Masking Pinning
open scoped Classical
noncomputable section
variable {m k h : ℕ}

def fineTilt : ℝ := 1/10^40

theorem fine_budget : ∀ᶠ m : ℕ in atTop, tariff m ≤ gain ∧
    30000 ≤ cutoff fineTilt * m ∧
    -(gain/4)*(m:ℝ)^2 + (m + (fineTilt*30000)*(m:ℝ)^2) ≤ -(smallLimit m:ℝ)/8 := by
  have hp : 0 < cutoff fineTilt := cutoff_pos (by unfold fineTilt; norm_num)
  have ht : Tendsto (fun m : ℕ ↦ (m:ℝ)^(0.98:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.98)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Mesh.log_small (by norm_num : (0:ℝ) < 1/10^34),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (10^34*(1+2*log 3))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (30000/cutoff fineTilt)),
    ht.eventually (eventually_ge_atTop (10^34)),eventually_ge_atTop (10^34)]
    with m hl hb hc ht hm
  have hr : (10:ℝ)^34 ≤ m := by exact_mod_cast hm
  have hm' : 0 < m := by omega
  refine ⟨?_,(div_le_iff₀ hp).mp hc |>.trans_eq (mul_comm _ _),?_⟩
  · rw [tariff,div_le_iff₀ (by positivity),log_mul (by norm_num) (by positivity)]
    unfold gain; linarith
  have hs : (10:ℝ)^34 * smallLimit m ≤ (m:ℝ)^2 := by
    apply (mul_le_mul ht (Nat.floor_le (by positivity : 0 ≤ (m:ℝ)^(1.02:ℝ)))
      (Nat.cast_nonneg _) (by positivity)).trans_eq
    rw [← rpow_add (by positivity),show (0.98:ℝ)+1.02 = ↑(2:ℕ) by norm_num,rpow_natCast]
  unfold gain fineTilt
  linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) m),sq_nonneg (m:ℝ)]

theorem exact_majorant (hm : 10^19+3 ≤ m) {Z : Cell m → ℂ} (hz : ∀ e, ‖Z e‖ = 1)
    {d : Fin m} {u v : Fin (m-1) ↪ Fin m} (s : Best {d} Z u v)
    (hd : Masking.decay (Pinning.block Z u v) < 40)
    {R : ℝ} (hr : score {d} Z u v ≤ R) :
    ∃ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) ∧ (∀ i, ‖b i‖ = 1) ∧
      let W := rescale Z a b
      reserve W (1+({d}:Finset (Fin m)).card) ≤ 30000 ∧
      Estimate W (exactOn u W) (deleted u) {d} ((m-1).factorial * R) := by
  obtain ⟨a,b,ha,hb,he⟩ := block_gauge hz u v
  let W := rescale Z a b
  have hw (e) : ‖W e‖ = 1 := by simp [W,rescale,hz,ha,hb]
  have hm' : 0 < m := by omega
  have hn : (10:ℝ)^19 ≤ (↑(m-1:ℕ):ℝ) := by exact_mod_cast (show 10^19 ≤ m-1 by omega)
  have hs := exact_estimate hm' (by simp; omega) (s.rescale ha hb) hw
    (by omega) (by omega) (he.trans (by linarith))
  have ht : ((m-({d}:Finset (Fin m)).card).factorial:ℝ) * score {d} W u v ≤
      (m-1).factorial * R := by
    rw [card_singleton]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa only [score,W,block_rescale ha hb] using hr
  refine ⟨a,b,ha,hb,?_,hs.phase,hs.centre,hs.error,hs.nonneg,?_,hs.pos.trans ht⟩
  · have hv := extend_deviation hm' hw he
    rw [show m-(m-1) = 1 by omega,Nat.cast_one] at hv
    change reserve W _ ≤ _
    simp only [reserve,card_singleton,Nat.cast_add,Nat.cast_one]
    linarith
  intro n hn r c hc
  exact (hs.minors n hn r c hc).trans ht

theorem close : CloseEstimate := by
  filter_upwards [fine_budget,smooth_phase,eventually_ge_atTop (10^19+3)]
    with m hf hsm hm k h hh _ hk f w hw
  intro e d hd u v s hv
  have hkm : k < m := by omega
  by_cases hs : Smooth hkm.le w
  · exact hsm k hkm h f w hw hs d hd u v s
  let Z := unfoldRows e w
  have hz (x) : ‖Z x‖ = 1 := hw _
  obtain ⟨l,R,hR,hp,he⟩ := nonsmooth_majorant hm hk hw hd hf.1 hs s hv
  obtain ⟨a,b,ha,hb,hv',hc⟩ := exact_majorant hm hz s hv hR
  let W := rescale Z a b
  let E : ℝ := (m-1).factorial * R
  have hE : 0 ≤ E := hc.pos
  have hr : ∑ i, unpaid {d} (deleted u) i = 0 := by
    rw [deleted_sum s,card_singleton,Nat.sub_self,Nat.cast_zero,zero_mul]
  apply discounted_phase (by omega) hh hd f hw (exactOn u W) l _
    (B := E^(m^2) * exp (m + (fineTilt*30000)*(m:ℝ)^2)) (by positivity)
  · intro y
    rw [← fixed_rescale _ _ _ _ _ ha hb]
    exact discounted_joint (by omega) hc y (fun t ↦ discount l (y t d))
      (by intro t; unfold discount gain; split <;> norm_num)
      (fun t ↦ he a b ha hb (y t))
      (fun _ h ↦ unpinned_allowed hd (mem_filter.mp (mem_filter.mp h).1).1)
      (by unfold fineTilt; norm_num) (by unfold fineTilt; norm_num) hr hv' hf.2.1
  rw [mul_left_comm,← exp_add,show E = (m-1).factorial * R by rfl,mul_pow,mul_assoc]
  have hpos : 0 ≤ R := (mul_nonneg (exp_pos _).le s.pos.le).trans hR
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hf.2.2)
    (pow_nonneg hpos _)).trans hp) (by positivity)

theorem degree_estimate : DegreeEstimate := degree_of_close close

theorem interior_spectrum : InteriorSpectrum :=
  spectrum_of_tails degree_estimate few ThinStack.many

end
end
end Sudoku.Rect.Stack
