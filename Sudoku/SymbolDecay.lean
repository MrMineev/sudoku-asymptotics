module

public import Sudoku.MarkedDamping
public import Sudoku.PhaseDistance

/-! # Simultaneous phase decay and inverse-size savings for marks -/

namespace Sudoku.Network
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {c : Centres m} {K D : ℝ}

def markCount (p : Mask m) := ∑ i, (p i).card

theorem sum_active (p : Mask m) : ∑ s, (active p s).card = markCount p := by
  have h (s) : (active p s).card = ∑ i, if s ∈ p i then 1 else 0 := by
    simp [active]
  simp_rw [h]
  rw [sum_comm]
  simp [markCount]

def envelope (m : ℕ) (D K : ℝ) (p : Mask m) :=
  (m.factorial : ℝ)^(m^2) * exp (-(m : ℝ) * D / 128) *
    ((1+K) * exp (9/8) / m) ^ markCount p

theorem symbol_bound (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hd : PhaseDistanceAtLeast z D) (hk : 0 ≤ K) (hc : ∀ i j, m * ‖c i j‖ ≤ K)
    (p : Mask m) (y : Labels m) :
    ‖symbolProduct z c p y‖ ≤ envelope m D K p := by
  let t := 1 / (128 * (m : ℝ)^3)
  have ht : t * (m : ℝ)^3 ≤ 1/128 := by unfold t; field_simp; exact le_rfl
  rw [symbolProduct,norm_prod]
  apply (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦
    marked_bound_phase hm hz hk hc (by unfold t; positivity) ht (active p s) (requests y s)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,
    sum_active,mul_pow,← exp_nat_mul,Nat.cast_pow,envelope]
  have hr := mul_le_mul_of_nonneg_left (hd.energy hz) (by unfold t; positivity :
    0 ≤ (m : ℝ)^2 * t)
  have hh : (m : ℝ)^2 * t * ((m : ℝ)^2 * D) = m * D / 128 := by unfold t; field_simp
  gcongr
  linarith

theorem frequency_bound (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hd : PhaseDistanceAtLeast z D) (hk : 0 ≤ K) (hc : ∀ i j, m * ‖c i j‖ ≤ K)
    (p : Mask m) (x : Labels m) :
    ‖atFrequency z c p x‖ ≤ envelope m D K p * ∑ y, ‖response p x y‖ := by
  rw [frequency_factor,norm_div,show ‖∏ e, z e ^ m‖ = 1 by simp [norm_prod,norm_pow,hz],
    div_one,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (symbol_bound hm hz hd hk hc p y) (norm_nonneg _)

def spike (z : Cell m → ℂ) (i j : Fin m) :=
  (markedMatrix z 0 {i} (fun _ ↦ j)).permanent

def marginal (z : Cell m → ℂ) : Centres m :=
  fun i j ↦ spike z i j / (permMatrix z).permanent

theorem marked_one (z : Cell m → ℂ) (c : Centres m) (i : Fin m) (v : Fin m → Fin m) :
    (markedMatrix z c {i} v).permanent =
      spike z i (v i) - c i (v i) * (permMatrix z).permanent := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h (b : Centres (n+1)) (w : Fin (n+1) → Fin (n+1)) :
        (markedMatrix z b {i} w).permanent =
          ∑ j, markedMatrix z b {i} w j i * (minor (permMatrix z) j i).permanent :=
      expand_change fun r l hl ↦ by simp [markedMatrix,permMatrix,hl]
    rw [spike,h,h,expand_column (permMatrix z) i,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases he : j = v i <;> simp [markedMatrix,permMatrix,he] <;> ring

theorem marginal_single (hp : (permMatrix z).permanent ≠ 0)
    {I : Finset (Fin m)} (hi : I.card = 1) (v : Fin m → Fin m) :
    (markedMatrix z (marginal z) I v).permanent = 0 := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp hi
  rw [marked_one,marginal,div_mul_cancel₀ _ hp,sub_self]

theorem frequency_single (hp : (permMatrix z).permanent ≠ 0)
    {p : Mask m} {s : Symbol m} (hs : (active p s).card = 1) (x : Labels m) :
    atFrequency z (marginal z) p x = 0 := by
  have h (y) : symbolProduct z (marginal z) p y = 0 :=
    prod_eq_zero (mem_univ s) (marginal_single hp hs _)
  simp [frequency_factor,h]

theorem marginal_bound (hz : ∀ e, ‖z e‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖) (i j : Fin m) :
    m * ‖marginal z i j‖ ≤ exp (9/8) / δ := by
  have hm : 0 < m := i.pos
  have hf : (0 : ℝ) < m.factorial := by positivity
  have hv : 0 < ‖(permMatrix z).permanent‖ := lt_of_lt_of_le (by positivity) hp
  have hu := marked_bound_phase (z := z) (c := 0) (K := 0) (t := 0) hm hz le_rfl
    (by simp) le_rfl (by norm_num) {i} (fun _ ↦ j)
  have hh : ‖spike z i j‖ ≤ m.factorial * (exp (9/8) / m) := by
    simpa only [spike,zero_mul,neg_zero,exp_zero,mul_one,add_zero,one_mul,
      card_singleton,pow_one] using hu
  rw [marginal,norm_div,← mul_div_assoc,div_le_div_iff₀ hv hδ]
  calc
    _ ≤ m * (m.factorial * (exp (9/8) / m)) * δ := by gcongr
    _ = exp (9/8) * (m.factorial * δ) := by field_simp
    _ ≤ _ := by gcongr

end
end
end Sudoku.Network
