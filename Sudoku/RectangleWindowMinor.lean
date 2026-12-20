module

public import Sudoku.RectangleWindowAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common majorant from minors of codimensions one and three -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Pinning Mesh
open scoped Classical
noncomputable section
variable {m k n : ℕ} {Z : Cell m → ℂ} {a b : Fin m → ℂ}

theorem block_rescale (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (Z : Cell m → ℂ) (u v : Fin k ↪ Fin m) :
    modulus (Pinning.block (rescale Z a b) u v) = modulus (Pinning.block Z u v) := by
  change modulus (rescale (Pinning.block Z u v) (a ∘ u) (b ∘ v)) = _
  simp [modulus,permanent_rescale,norm_prod,Function.comp,ha,hb]

theorem pool_three (hz : ∀ x, ‖Z x‖ = 1) (hk : m = k+3) (u v : Fin k ↪ Fin m) :
    (exp (-(2*tariff m)) * modulus (Pinning.block Z u v))^(m^2) *
      exp (-(smallLimit m:ℝ)/8) ≤ allowancePool Z := by
  have hn : k ≤ m := by omega
  let W := Pinning.block Z u v
  have hw (x) : ‖W x‖ = 1 := hz _
  have hm : modulus W ≤ lifted W := le_mul_of_one_le_right (by unfold modulus; positivity)
    (one_le_exp (by unfold excess; split <;> linarith))
  have hp := (pow_le_pow_left₀ (by unfold modulus; positivity) hm (m^2)).trans
    (pow_le_pow_of_le_one (lifted_nn W) (lifted_le hw) (by gcongr : k^2 ≤ m^2))
  apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_pool (tariff m) Z u v hn)
    (exp_pos _).le)
  rw [mul_pow,← exp_nat_mul,Nat.cast_pow,mul_right_comm,← exp_add,← mul_assoc,
    Pinning.penalty,← exp_add,show m-k = 3 by omega]
  apply mul_le_mul _ hp (by unfold modulus; positivity) (exp_pos _).le
  rw [exp_le_exp]; push_cast; linarith

theorem skew_step {W : Cell (n+2) → ℂ} (hw : ∀ e, ‖W e‖ = 1)
    (hs : skew W) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ p : Cuts n, modulus (W ∘ retain p) ≤ M) :
    modulus W ≤ exp (-((1/10^14)^2/8)) * M := by
  rcases hs with h|h
  · exact spread_step hw h hm hb
  rw [← modulus_flip W]
  apply spread_step (z := Mesh.flip W) (fun e ↦ hw e.swap) h hm
  intro p
  rw [show Mesh.flip W ∘ retain p = Mesh.flip (W ∘ retain p.swap) by rfl,modulus_flip]
  exact hb _

def omitSlot (j : Fin (n+1)) : Fin n ↪ Fin (n+1) := ⟨skip j,skip_inj j⟩

theorem cut_rescale {a b : Fin (n+1) → ℂ} (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (Z : Cell (n+1) → ℂ) (d j : Fin (n+1)) :
    modulus (cut (rescale Z a b) d j) = modulus (cut Z d j) :=
  block_rescale ha hb Z (omitSlot d) (omitSlot j)

theorem cut_force {Z : Cell (n+1) → ℂ} (hz : ∀ x, ‖Z x‖ = 1)
    (d : Fin (n+1)) (y : Fin (n+1) → Fin (n+1)) :
    ‖(force {d} y (permMatrix Z)).permanent‖ =
      n.factorial * modulus (cut Z d (y d)) := by
  have he : force {d} y (permMatrix Z) = fixSlot (permMatrix Z) d (y d) := by
    ext i j
    by_cases h : j = d <;> by_cases t : i = y d <;> simp [force,fixSlot,h,t]
  rw [he,fixSlot_perm,norm_mul,show ‖permMatrix Z (y d) d‖ = 1 from hz _,one_mul,
    modulus,mul_div_cancel₀ _ (by positivity : (n.factorial:ℝ) ≠ 0)]
  rfl

set_option maxHeartbeats 600000 in
theorem skew_majorant {Z : Cell (n+3) → ℂ} (hz : ∀ x, ‖Z x‖ = 1)
    {d l : Fin (n+3)} {u v : Fin (n+2) ↪ Fin (n+3)} (s : Best {d} Z u v)
    {a b : Fin (n+3) → ℂ} (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hs : ∀ j, j ≠ l → skew (cut (rescale Z a b) d j))
    (ht : tariff (n+3) ≤ gain) :
    ∃ R, score {d} Z u v ≤ R ∧
      R^((n+3)^2) * exp (-(smallLimit (n+3):ℝ)/8) ≤ allowancePool Z ∧
      ∀ j, modulus (cut Z d j) ≤ discount l j * R := by
  let F (p : Choice n (n+3)) := modulus (Pinning.block Z p.1 p.2)
  let e := Fin.castLEEmb (show n ≤ n+3 by omega)
  obtain ⟨p,_,hp⟩ := exists_max_image univ F ⟨(e,e),mem_univ _⟩
  let R := max (score {d} Z u v) (exp (-(2*tariff (n+3))) * F p)
  have hR : score {d} Z u v ≤ R := le_max_left _ _
  refine ⟨R,hR,?_,?_⟩
  · unfold R
    rcases max_choice (score {d} Z u v) (exp (-(2*tariff (n+3))) * F p) with h|h <;> rw [h]
    · apply score_pool s hz
      rw [show n+3-1-(n+2) = 0 by omega,Nat.cast_zero]
      have hx : 0 ≤ excess (Masking.decay (Pinning.block Z u v)) := by
        unfold excess; split <;> linarith
      linarith [mul_nonneg hx (sq_nonneg (↑(n+3:ℕ):ℝ))]
    exact pool_three hz rfl p.1 p.2
  intro j
  unfold discount
  split
  · rw [one_mul]
    have h := s.major (n+2) (by simp) (omitSlot d) (omitSlot j) (fun i ↦ by simp [omitSlot,skip_ne])
    rw [score,card_singleton,show n+3-1-(n+2) = 0 by omega,Nat.cast_zero,neg_zero,
      zero_div,exp_zero,one_mul] at h
    exact h.trans hR
  next hj =>
    have hf : 0 ≤ F p := by unfold F modulus; positivity
    rw [← cut_rescale ha hb]
    apply (skew_step (W := cut (rescale Z a b) d j)
      (fun x ↦ by simp [cut,rescale,hz,ha,hb]) (hs j hj) hf (by
      intro q
      let g (i : Fin (n+3)) (r : Pair n) : Fin n ↪ Fin (n+3) :=
        ⟨fun x ↦ skip i (keep r x),(skip_inj i).comp ((skip_inj r.1).comp (skip_inj r.2))⟩
      exact (block_rescale ha hb Z (g d q.1) (g j q.2)).le.trans
        (hp (g d q.1,g j q.2) (mem_univ _)))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (by unfold gain; norm_num : 0 ≤ 1-gain))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hf
    rw [← div_le_iff₀ (exp_pos _),← exp_sub]
    apply le_trans (b := exp (-(2*gain)))
    · rw [exp_le_exp]; unfold gain at *; linarith
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _)
      (by unfold gain; norm_num : 0 ≤ 1-gain))
    unfold gain; norm_num

theorem nonsmooth_majorant (hm : 10^19+3 ≤ m) (hk : k+1 < m) {w : Array m k}
    (hw : ∀ e, ‖w e‖ = 1) {d : Fin m}
    (hd : slot (slotMap (Nat.le_of_succ_le hk.le)) d = none)
    (ht : tariff m ≤ gain) (hs : ¬Smooth (Nat.le_of_succ_le hk.le) w)
    {u v : Fin (m-1) ↪ Fin m} :
    let W := unfoldRows (slotMap (Nat.le_of_succ_le hk.le)) w
    Best {d} W u v → Masking.decay (Pinning.block W u v) < 40 →
    ∃ l R, score {d} W u v ≤ R ∧ R^(m^2) * exp (-(smallLimit m:ℝ)/8) ≤ allowancePool W ∧
      ∀ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) → (∀ i, ‖b i‖ = 1) → ∀ y : Fin m → Fin m,
        ‖(force {d} y (permMatrix (rescale W a b))).permanent‖ ≤
          discount l (y d) * ((m-1).factorial * R) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
  intro W s hv
  have hz (x) : ‖W x‖ = 1 := hw _
  obtain ⟨a,b,ha,hb,ho,hr,hc⟩ := optimal W
  obtain ⟨l,hl⟩ := skew_except (by omega) hk hw hd ha hb hs hr hc
    (gauge_mass (by omega) hz hv ho)
  obtain ⟨R,hR,hp,he⟩ := skew_majorant hz s ha hb hl ht
  refine ⟨l,R,hR,hp,?_⟩
  intro p q hp hq y
  rw [cut_force (by simp [rescale,hz,hp,hq]),cut_rescale hp hq,
    mul_left_comm (discount _ _)]
  exact mul_le_mul_of_nonneg_left (he _) (Nat.cast_nonneg _)

end
end
end Sudoku.Rect.Stack
