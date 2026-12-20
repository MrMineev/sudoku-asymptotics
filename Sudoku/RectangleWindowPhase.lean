module

public import Sudoku.RectangleWindowEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing from a line gauge to the unnormalized intermediate-degree bound -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Filter Network Pinning
open scoped Classical
noncomputable section
variable {m k h n : ℕ} {w : Array m k} {hk : k ≤ m} {d : Fin m}

theorem factor_gauge_ne (hk : k < m) (f : Placement m h) (a : Line m k → ℂ)
    (hn : generating f (gauge a w) ≠ 0) :
    generating f w ≠ 0 := by
  rw [generating_product,prod_ne_zero_iff] at hn ⊢
  intro s hs
  obtain ⟨b,_⟩ := generating_permanents hk f w
  have he : gauge a w ∘ view (b s) = rescale (w ∘ view (b s))
      (fun i ↦ a (.inl (slot (b s) (number f s i))))
      (fun j ↦ a (.inr (number f s j).val)) := by
    funext e; exact gauge_apply _ _ _
  have ht := hn s hs
  rw [factor_view (b s),he,permanent_rescale] at ht
  rw [factor_view (b s)]
  exact div_ne_zero (fun h ↦ ht (by simp [h])) (factorial_ne _)

theorem lines_ne (hm : 2 ≤ m) (hk : k < m) (f : Placement m h)
    (hw : ∀ e, ‖w e‖ = 1) (hl : LineBound (unfoldRows (slotMap hk.le) w - 1) (1/100000)) :
    generating f w ≠ 0 := by
  obtain ⟨a,_,_,hc⟩ := scale_array hk (by norm_num) le_rfl _ hl (L := 2)
    (fun e ↦ (norm_sub_le _ _).trans (by rw [hw,norm_one]; norm_num))
  apply factor_gauge_ne hk f a
  obtain ⟨b,_⟩ := generating_permanents hk f w
  rw [generating_product,prod_ne_zero_iff]
  intro s _
  rw [factor_view (b s)]
  have hb := (hc.view_mild hm (by norm_num) (b s)).budget
  exact div_ne_zero (permanent_ne_zero_of_means
    (fun i ↦ by linarith [hb.rows i]) (fun j ↦ by linarith [hb.cols j])) (factorial_ne _)

theorem averaged_phase (f : Placement m h) (c : Centre m k) (hn : generating f w ≠ 0) :
    ∑ σ, atPhase (permuted f σ) 1 w c =
      ((Fintype.card (BoxOrder m h):ℂ) *
        ((multiplicity m k h : ℂ) / monomial w (target m k h) * generating f w)) •
          vector f w c := by
  have he (g : Placement m h) (L : Inserts m k) :
      markedFactors g w L = generating f w * localRatio g w L := by
    rw [localRatio,prod_div_distrib,← generating_product,generating_same g f,
      mul_div_cancel₀ _ hn,markedFactors]
  have hb : (Fintype.card (BoxOrder m h):ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  funext p x
  simp only [Finset.sum_apply,unpinned_phase,draw_card,he,Pi.smul_apply,smul_eq_mul,
    vector,coefficient,mul_assoc,← mul_sum]
  rw [sum_comm]
  simp_rw [← sum_mul]
  field_simp
  rfl

theorem best_factor (hd : slot (slotMap hk) d = none) (hw : ∀ e, ‖w e‖ = 1)
    {u v : Fin (m-1) ↪ Fin m} (s : Best {d} (unfoldRows (slotMap hk) w) u v)
    (f : Placement m h) (x : Symbol m) :
    ‖factor f x w‖ ≤ score {d} (unfoldRows (slotMap hk) w) u v := by
  cases m with
  | zero => exact Fin.elim0 d
  | succ n =>
    let Z := unfoldRows (slotMap hk) w
    let a (j : Fin (n+1)) : Fin n ↪ Fin (n+1) := ⟨skip j,skip_inj j⟩
    have he (j) : ‖(fixSlot (permMatrix Z) d j).permanent / (n.factorial:ℂ)‖ ≤
        score {d} Z u v := by
      have ht := s.major n (by simp) (a d) (a j) (fun i ↦ by simp [a,skip_ne])
      rw [score,card_singleton,show n+1-1-n = 0 by omega,Nat.cast_zero,neg_zero,
        zero_div,exp_zero,one_mul] at ht
      rw [fixSlot_perm,norm_div,norm_mul,Complex.norm_natCast,
        show ‖permMatrix Z j d‖ = 1 from hw _,one_mul]
      exact ht
    obtain ⟨b,hb,ht⟩ := dummy_average f x _ hd (z := w) (fun _ ↦ hw _)
    have hf : modify w 1 = w := by funext e; rcases e with ⟨_|i,j⟩ <;> simp [modify]
    specialize ht 1
    rw [hf] at ht
    rw [ht]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun j _ ↦ (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (he j) (norm_nonneg (b j)))).trans_eq
    rw [← sum_mul,hb,one_mul]

def Smooth (hk : k ≤ m) (w : Array m k) :=
  ∃ a : Line m k → ℂ, (∀ l, a l ≠ 0) ∧ (∀ e, ‖gauge a w e‖ = 1) ∧
    deviation (unfoldRows (Fin.castLEEmb hk) (gauge a w)) ≤ 10^6 ∧
    LineBound (unfoldRows (slotMap hk) (gauge a w) - 1) (1/100000)

theorem smooth_phase : ∀ᶠ m : ℕ in atTop, ∀ k (hk : k < m) h (f : Placement m h)
    (w : Array m k), (∀ e, ‖w e‖ = 1) → Smooth hk.le w →
    ∀ d, slot (slotMap hk.le) d = none → ∀ u v : Fin (m-1) ↪ Fin m,
      Best {d} (unfoldRows (slotMap hk.le) w) u v →
      DegreePhase f hk.le w (window m k) := by
  filter_upwards [window_energy,eventually_ge_atTop 2] with m he hm k hk h f w hw hs d hd u v s
  obtain ⟨a,ha,hu,hv,hl⟩ := hs
  obtain ⟨c,hc⟩ := he k hk h f _ hv hu hl
  rw [vector_gauge hk f a ha] at hc
  have hn := factor_gauge_ne hk f a (lines_ne hm hk f hu hl)
  have hb : ‖generating f w‖ ≤ score {d} (unfoldRows (slotMap hk.le) w) u v ^ (m^2) := by
    rw [generating_product,norm_prod]
    simpa [Symbol] using prod_le_prod₀ (s := univ) (fun _ _ ↦ norm_nonneg _)
      (fun x _ ↦ best_factor hd hw s f x)
  refine ⟨c,?_⟩
  rw [averaged_phase f c hn,size_smul,norm_mul,norm_mul,norm_div,Complex.norm_natCast,
    Complex.norm_natCast,show ‖monomial w (target m k h)‖ = 1 by simp [monomial,norm_prod,hw],
    div_one,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  apply score_pool s (fun _ ↦ hw _)
  rw [Nat.sub_self,Nat.cast_zero,zero_div,mul_zero,sub_zero,zero_add]
  have : 0 ≤ excess (Masking.decay (Pinning.block (unfoldRows (slotMap hk.le) w) u v)) := by
    unfold excess; split <;> linarith
  linarith [mul_nonneg this (sq_nonneg (m:ℝ)),Nat.cast_nonneg (α := ℝ) (smallLimit m)]

end
end
end Sudoku.Rect.Stack
