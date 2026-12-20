module

public import Sudoku.AbsoluteTail
public import Sudoku.MiddleEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Zero-centred low degrees on the complement of the table comparison region -/

namespace Sudoku.Network.Masking
@[expose] public section
open Real Filter Finset Mesh
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

private theorem floor_mark (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (I : Finset (Fin m)) (v : Fin m → Fin m) :
    ‖(markedMatrix z 0 I v).permanent‖ ≤
      m.factorial * floorMod z * (exp 5)^I.card := by
  by_cases hi : I = ∅
  · subst I
    rw [marked_empty,card_empty,pow_zero,mul_one,mul_comm,← div_le_iff₀ (by positivity)]
    exact le_max_left _ _
  have hn : 1 ≤ I.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hi)
  have h := marked_bound_phase (t := 0) (c := 0) hm hz (le_refl (0:ℝ)) (by simp)
    le_rfl (by norm_num) I v
  rw [zero_mul,neg_zero,exp_zero,mul_one,add_zero,one_mul] at h
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : exp (9/8) / (m:ℝ) ≤ exp 5 * (Mesh.mass m * exp (-1)) := by
    rw [mul_left_comm,← exp_add,div_le_iff₀ (by positivity)]
    have ht : 3 * exp (9/8) ≤ exp (5 + -1) := by
      rw [← le_div_iff₀ (exp_pos _),← exp_sub]
      linarith [add_one_le_exp (5 + -1 - 9/8)]
    linarith [mul_le_mul_of_nonneg_right ht
        (mul_nonneg (Mesh.mass_pos hm).le (Nat.cast_nonneg (α := ℝ) m)),
      mul_le_mul_of_nonneg_left (Mesh.mass_lower hm) (exp_pos (9/8)).le]
  rw [show I.card = 1 + (I.card-1) by omega,pow_add,pow_add,pow_one,pow_one,
    mul_comm (floorMod z),mul_right_comm (exp 5)]
  apply mul_le_mul (he.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le))
    _ (by positivity) (mul_nonneg (exp_pos _).le (floorMod_pos hm z).le)
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_self (exp_pos _).le (by exact_mod_cast hm)).trans
    (exp_le_exp.mpr (by norm_num))

theorem crude_energy (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1) (c : Centres m)
    (p : Mask m) {B : ℝ}
    (hb : ∀ y, ‖symbolProduct z c p y‖ ≤ B * (exp 5)^markCount p) :
    outputEnergy (atFrequency z c) p ≤ B^2 * exp ((18 + 2 * log m) * markCount p) := by
  let d : Fin m := ⟨0,hm⟩
  let C := B * (exp 5)^markCount p
  have ht := (flat_gram d p).trans (mul_le_mul_of_nonneg_left (flat_row d p) (by positivity))
  apply (Letters.energy_le hz c p).trans
  apply le_trans (b := C^2 * ((8 * (m:ℝ))^markCount p * (m * exp 4)^markCount p))
  · apply le_trans _ (mul_le_mul_of_nonneg_left ht (sq_nonneg C))
    simp only [mul_sum]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    rw [sq C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hb x) (hb y) (norm_nonneg _)
      ((norm_nonneg _).trans (hb x))) (prod_nonneg fun _ _ ↦ abs_nonneg _)
  unfold C
  rw [mul_pow,mul_assoc,← pow_mul,mul_comm (markCount p) 2,pow_mul,← mul_pow,← mul_pow,
    mul_comm (18 + _),exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  have he : 8 ≤ exp 4 := by
    rw [show (4:ℝ) = 2+2 by norm_num,exp_add]
    nlinarith [add_one_le_exp 2]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) (by positivity)) (sq_nonneg _)).trans_eq
  rw [exp_add,show 2 * log m = log m + log m by ring,exp_add (log _),exp_log (by positivity),
    show exp 18 = exp 5 ^ 2 * exp 4 * exp 4 by
      rw [← exp_nat_mul,← exp_add,← exp_add]; norm_num]
  ring

def lowCost (m : ℕ) := 1 + (18 + 5*log m) * lower m

theorem crude_joint (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1) (c : Centres m)
    {B : ℝ} (hn : 0 ≤ B)
    (hb : ∀ p y, ‖symbolProduct z c p y‖ ≤ B * (exp 5)^markCount p) :
    joint (interval m 0 (lower m)) (atFrequency z c) ≤ B * exp (lowCost m) := by
  let t := ((m:ℝ)^3)⁻¹
  have hl := log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m)
  apply le_of_sq_le_sq _ (by positivity)
  rw [joint_square,mul_pow]
  apply le_trans (b := B^2 * exp ((18+5*log m)*lower m) *
    ∑ p ∈ interval m 0 (lower m), t^markCount p)
  · rw [mul_sum]
    apply sum_le_sum
    intro p h
    apply (crude_energy hm hz c p (hb p)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have ht : t = exp (-(3 * log m)) := by
      rw [exp_neg,show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log (by positivity)]
    rw [ht,← exp_nat_mul,← exp_add,exp_le_exp]
    have ha := Nat.cast_le (α := ℝ) |>.mpr (mem_Ico.mp (mem_filter.mp h).2).2.le
    linarith [mul_le_mul_of_nonneg_left ha hl]
  have ht : ∑ p ∈ interval m 0 (lower m), t^markCount p ≤ exp 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by unfold t; positivity)).trans
      (mask_mass hm)
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
  rw [mul_assoc,← exp_add,← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp,lowCost]
  push_cast
  linarith [mul_nonneg hl (Nat.cast_nonneg (α := ℝ) (lower m)),Nat.cast_nonneg (α := ℝ) (lower m)]

theorem lowCost_small :
    ∀ᶠ m : ℕ in atTop, lowCost m + 4*m ≤ (m:ℝ) * growth m / 256 := by
  have ht := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 20⁻¹)).bound
    (by norm_num : (0:ℝ) < 1/1000000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,growth_large,
    eventually_ge_atTop 1] with m hh hg hm
  change ‖log m ^ (2:ℝ)‖ ≤ 1 / 1000000 * ‖growth m‖ at hh
  rw [Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (by linarith [hg.1] : 0 ≤ growth m)] at hh
  have hl := log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : (lower m:ℝ) ≤ 100 * log m * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  unfold lowCost
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 18 + 5*log m),
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hg.2 (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hg.1 (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hm' hl]

def central (m : ℕ) (ζ : ℂ) :=
  univ.filter fun f : Frequencies m (m^4) ↦ phase ζ f ∈ comparisonSet m

theorem low_tail : ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
    joint (interval m 0 (lower m)) (piece ζ 0 (central m ζ)ᶜ) ≤ exp (-(m:ℝ)) := by
  filter_upwards [absolute_tail,lowCost_small,count_loss,eventually_ge_atTop 3]
    with m ht hl hc hm ζ hz
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hs : 0 < (skeletonCount m:ℝ) := Nat.cast_pos.mpr (skeleton_pos _)
  let C := (m.factorial:ℝ)^(m^2) * exp (lowCost m)
  let F := (comparisonSet m)ᶜ.indicator (fun z ↦ floorMod z ^ (m^2))
  apply (piece_le _ _ _ _).trans
  rw [div_le_iff₀ hs]
  apply le_trans (b := (∑ k : Frequencies m (m^4), C * F (phase ζ k)) / ((m^4:ℕ):ℝ)^(m^2))
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (central m ζ)ᶜ) (fun k _ _ ↦
      mul_nonneg (by unfold C; positivity) (Set.indicator_nonneg
        (fun z _ ↦ pow_nonneg (floorMod_pos hm' z).le _) _)))
    apply sum_le_sum
    intro k hk
    let w := phase ζ k
    have hw (e) : ‖w e‖ = 1 := by simp [w,phase,hz.norm'_eq_one (by positivity)]
    have hp : w ∈ (comparisonSet m)ᶜ := fun h ↦ mem_compl.mp hk (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hn := floorMod_pos hm' w
    unfold C
    rw [Set.indicator_of_mem hp,mul_right_comm,← mul_pow]
    apply crude_joint hm' hw _ (by positivity)
    intro p y
    rw [symbolProduct,norm_prod]
    apply (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦
      floor_mark hm' hw (active p s) (requests y s)).trans_eq
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,sum_active]
  rw [← mul_sum,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (ht ζ hz) (show 0 ≤ C by unfold C; positivity)).trans
  have ha := (mass_skeleton hm).trans hc
  rw [mul_pow] at ha
  apply le_trans (b := ((m.factorial:ℝ)^(m^2) * Mesh.mass m^(m^2)) *
    (3 * exp (lowCost m) * exp (-(m:ℝ)*growth m/256)))
  · unfold C; exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right ha (by positivity)).trans
  rw [mul_assoc,mul_comm (exp (-(m:ℝ)))]
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply le_trans (b := exp m * (exp 2 * exp (lowCost m) * exp (-(m:ℝ)*growth m/256)))
  · gcongr; linarith [add_one_le_exp 2]
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith [show (3:ℝ) ≤ m by exact_mod_cast hm]

end
end
end Sudoku.Network.Masking
