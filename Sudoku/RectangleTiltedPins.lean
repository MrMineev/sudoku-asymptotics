module

public import Sudoku.RectangleDegreeMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recover an exponential in the total number of marks on the fixed-slot mesh -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Network.Masking Pinning
open scoped Classical
noncomputable section
variable {m k n h : ℕ} {hk : k ≤ m} {H : Finset (Fin m)} {z : Cell m → ℂ}
  {P : Finset (Marks m k)} {L : ℝ}

theorem fixed_tilt (hm : 0 < m) (hh : 2*H.card ≤ m)
    {u v : Fin n ↪ Fin m} (s : Best H z u v) (hz : ∀ e, ‖z e‖ = 1)
    (y : Assign m) (hp : ∀ p ∈ P, pad hk p ∈ allowed H)
    (hl : ∀ p ∈ P, L ≤ total p) :
    size P (fixedVector hk H y z (linearCentre z)) ≤
      ((m-H.card).factorial * score H z u v)^(m^2) *
        exp ((6 * reserve z (1+H.card) / 10^10) * (m:ℝ)^2 - L/2) := by
  have h := linear_estimate hm hh s hz
  have := h.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq]
  apply (fixed_sum hm h y hp (fun _ ↦ (exp_pos 1).le)
    (fun _ ↦ by linarith [exp_one_lt_d9]) (exp_pos (-L)).le (by
      intro p h
      apply (limited_rows hm (mem_filter.mp (hp p h)).2.1).trans
      rw [prod_pow_eq_pow_sum,← markCount,mul_pow,← exp_nat_mul,mul_left_comm,
        ← exp_add,pad_total]
      have := Masking.rebate_pos
      exact le_mul_of_one_le_right (by positivity)
        (one_le_exp_iff.mpr (by linarith [hl p h])))).trans
  rw [mul_assoc,← exp_add,mul_pow _ (exp _),← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp,Pinning.budget,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have hs : ∑ i, unpaid H (rowError z) i ≤ reserve z (1+H.card) * m := by
    apply le_trans (b := ∑ i, rowError z i)
    · apply sum_le_sum
      intro i _
      unfold unpaid
      split
      · exact rowError_nn _ _
      exact le_rfl
    apply (div_le_iff₀ (by positivity : (0:ℝ) < m)).mp
    change deviation z ≤ reserve z (1+H.card)
    unfold reserve
    exact le_add_of_nonneg_left (by positivity)
  have ht : ((m:ℝ) * exp 1 * reserve z (1+H.card) +
      3 * ∑ i, unpaid H (rowError z) i) / (10^10 * m) ≤
      6 * reserve z (1+H.card) / 10^10 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right exp_one_lt_d9.le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (reserve_pos z (1+H.card)).le),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (reserve_pos z (1+H.card)).le]
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (m:ℝ))]

theorem no_pins (m k : ℕ) (y : Labels m k) : pinWeight (fun _ ↦ false) y = 1 := by
  ext; simp [pinWeight,pinned]

theorem unpinned_allowed {d : Fin m} (hd : slot (slotMap hk) d = none)
    {p : Marks m k} (hp : p ∈ lightMasks m k) :
    pad hk p ∈ allowed {d} := by
  have he : p ∈ admissibleMarks m (fun _ : Fin k ↦ false) := by
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,?_⟩
    simp [pinned]
  simpa [fixedRows,pinned] using fixed_allowed hd he

theorem unpinned_size {d : Fin m} (hd : slot (slotMap hk) d = none)
    (f : Placement m h) {w : Array m k} (hw : ∀ e, ‖w e‖ = 1)
    (c : Centres m) (P : Finset (Marks m k)) (B : ℝ)
    (hb : ∀ u, size P (fixedVector hk {d} u (unfoldRows (slotMap hk) w) c) ≤ B) :
    size P (atPhase f 1 w (pulled hk c)) ≤
      (Fintype.card (Draw f k) : ℝ) / ((m-1).factorial:ℝ)^(m^2) * B := by
  have := words_nonempty m
  let y : Labels m k := fun _ ↦ Classical.arbitrary _
  simpa [no_pins,pinned] using pin_size hd (fun _ ↦ false) f y hw c P B
    (by simpa [fixedRows,pinned] using hb)

theorem degree_of_fixed {d : Fin m} (hd : slot (slotMap hk) d = none)
    (f : Placement m h) {w : Array m k} (hw : ∀ e, ‖w e‖ = 1)
    (c : Centres m)
    (hb : ∀ u, size P
        (fixedVector hk {d} u (unfoldRows (slotMap hk) w) c) ≤
      ((m-1).factorial:ℝ)^(m^2) * allowancePool (unfoldRows (slotMap hk) w)) :
    DegreePhase f hk w P := by
  refine ⟨pulled hk c,(size_sum _ _ _).trans ?_⟩
  apply (sum_le_sum fun σ _ ↦ unpinned_size hd (permuted f σ) hw c _ _ hb).trans_eq
  simp only [draw_card,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,div_mul_cancel₀
    _ (by positivity : ((m-1).factorial:ℝ)^(m^2) ≠ 0)]

theorem score_pool {d : Fin m} {u v : Fin n ↪ Fin m}
    (s : Best {d} z u v) (hz : ∀ e, ‖z e‖ = 1) (T : ℝ)
    (ht : T ≤ (((m-1-n:ℕ):ℝ) / 2048 + excess (Masking.decay (Pinning.block z u v)) -
      tariff m * ((m-1-n:ℕ):ℝ)) * (m:ℝ)^2 - smallLimit m / 8) :
    score {d} z u v ^ (m^2) * exp T ≤ allowancePool z := by
  have hn : n ≤ m-1 := by simpa using s.size
  have hm := d.isLt
  have hnm : n ≤ m := by omega
  let W := Pinning.block z u v
  have he : exp (-((m-1-n:ℕ):ℝ)/2048)^(m^2) * exp T ≤
      exp (tariff m * (m:ℝ)^2 - smallLimit m / 8) * Pinning.penalty (tariff m) m n *
        exp (excess (Masking.decay W))^(m^2) := by
    rw [Pinning.penalty,show m-n = m-1-n+1 by omega,← exp_nat_mul,← exp_nat_mul,
      ← exp_add,← exp_add,← exp_add,exp_le_exp]
    push_cast
    unfold W
    linarith
  unfold allowancePool
  apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_pool (tariff m) z u v hnm)
    (exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (lifted_nn W) (lifted_le (fun e ↦ hz (u e.1,v e.2)))
      (by gcongr : n^2 ≤ m^2)) (exp_pos _).le) (exp_pos _).le)
  have h : 0 ≤ Mesh.modulus W := s.pos.le
  rw [score,card_singleton,mul_pow,lifted,mul_pow]
  apply le_trans _ ((mul_le_mul_of_nonneg_left he (pow_nonneg h (m^2))).trans_eq ?_)
  · unfold W; exact le_of_eq (by ring)
  unfold Pinning.penalty
  ring

theorem distant_phase (hm : 2 ≤ m) (ht : tariff m ≤ 1/8192)
    {d : Fin m} (hd : slot (slotMap hk) d = none)
    (f : Placement m h) {w : Array m k} (hw : ∀ e, ‖w e‖ = 1)
    {u v : Fin n ↪ Fin m} (s : Best {d} (unfoldRows (slotMap hk) w) u v)
    (hp : P ⊆ largeMarks m k)
    (hs : n < m-1 ∨ 40 ≤ Masking.decay (Pinning.block (unfoldRows (slotMap hk) w) u v)
      ∨ P ⊆ upper m k) :
    DegreePhase f hk w P := by
  let Z := unfoldRows (slotMap hk) w
  let D := Masking.decay (Pinning.block Z u v)
  have hz (e) : ‖Z e‖ = 1 := hw _
  have hm' : 0 < m := by omega
  obtain ⟨a,b,ha,hb,hg⟩ := block_gauge hz u v
  let W := Sudoku.rescale Z a b
  have hw' (e) : ‖W e‖ = 1 := by simp [W,Sudoku.rescale,hz,ha,hb]
  have he : score {d} W u v = score {d} Z u v := by
    have he' : Pinning.block W u v = Sudoku.rescale (Pinning.block Z u v) (a ∘ u) (b ∘ v) := rfl
    simp [score,he',Mesh.modulus,permanent_rescale,norm_prod,Function.comp,ha,hb]
  apply degree_of_fixed hd f hw (linearCentre W)
  intro y
  rw [← fixed_rescale hk {d} y _ _ ha hb]
  let t : ℝ := if P ⊆ upper m k then 1 else 0
  have h := fixed_tilt (hk := hk) (P := P) (L := (smallLimit m + t * (m:ℝ)^2)/2) hm'
    (by simpa using hm) (s.rescale ha hb) hw' y
    (fun p h ↦ unpinned_allowed hd (mem_filter.mp (hp h)).1)
    (by
      intro p h
      have h1 : (smallLimit m:ℝ) ≤ total p := Nat.cast_le.mpr (mem_filter.mp (hp h)).2.le
      unfold t
      split
      next hu =>
        have h2 : (m:ℝ)^2 ≤ total p := by
          exact_mod_cast (le_of_not_ge (mem_filter.mp (hu h)).2)
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) (total p)])
  rw [he,card_singleton,mul_pow _ (score _ _ _ _),mul_assoc] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply score_pool s hz
  have hn : n ≤ m-1 := by simpa using s.size
  have hv : reserve W (1+1) ≤ 512*D + 8*((m-1-n:ℕ):ℝ) + 12 := by
    have hx := extend_deviation hm' hw' hg
    rw [show m-n = m-1-n+1 by omega,Nat.cast_add,Nat.cast_one] at hx
    unfold reserve
    push_cast
    linarith
  have hx : 6 * reserve W (1+1) / 10^10 - t/4 ≤
      ((m-1-n:ℕ):ℝ) / 2048 + excess D - tariff m * ((m-1-n:ℕ):ℝ) := by
    have hu := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (m-1-n))
    have ht' : 0 ≤ t := by unfold t; split <;> norm_num
    have hn' := Nat.cast_nonneg (α := ℝ) (m-1-n)
    unfold excess
    split
    · linarith [Nat.cast_nonneg (α := ℝ) (m-1-n)]
    next hD =>
      by_cases hU : P ⊆ upper m k
      · rw [show t = 1 from ite_eq_left hU]; linarith
      have hl : (1:ℝ) ≤ ((m-1-n:ℕ):ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt (hs.resolve_right (not_or.mpr ⟨hD,hU⟩))
      linarith
  linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (m:ℝ)),
    Nat.cast_nonneg (α := ℝ) (smallLimit m)]

open Filter in
theorem upper_phase : PhaseEstimate upper := by
  filter_upwards [tariff_small,eventually_ge_atTop 2] with m ht hm k h _ _ hk f w hw
  have hkm : k < m := by omega
  obtain ⟨d,hd⟩ := slot_onto hkm (slotMap hkm.le) none
  obtain ⟨n,u,v,s⟩ := best_exists {d} (unfoldRows (slotMap hkm.le) w)
  exact distant_phase hm ht hd f hw s (filter_subset _ _) (.inr (.inr (Subset.refl _)))

open Filter in
def CloseEstimate : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ k h, h < m → 0 < k → (hk : k+1 < m) →
    ∀ (f : Placement m h) (w : Array m k), (∀ e, ‖w e‖ = 1) →
    let e := slotMap (Nat.le_of_succ_le hk.le)
    ∀ d, slot e d = none → ∀ u v : Fin (m-1) ↪ Fin m,
      Best {d} (unfoldRows e w) u v →
      Masking.decay (Pinning.block (unfoldRows e w) u v) < 40 →
      DegreePhase f (Nat.le_of_succ_le hk.le) w (window m k)

open Filter in
theorem degree_of_close (hc : CloseEstimate) : DegreeEstimate := by
  refine degree_of_phase ?_ upper_phase
  filter_upwards [tariff_small,eventually_ge_atTop 2,hc] with m ht hm hc k h hh hp hk f w hw
  have hkm : k < m := by omega
  obtain ⟨d,hd⟩ := slot_onto hkm (slotMap hkm.le) none
  obtain ⟨n,u,v,s⟩ := best_exists {d} (unfoldRows (slotMap hkm.le) w)
  have hn : n ≤ m-1 := by simpa using s.size
  rcases hn.eq_or_lt with rfl|hn
  · by_cases hD : Masking.decay (Pinning.block (unfoldRows (slotMap hkm.le) w) u v) < 40
    · exact hc k h hh hp hk f w hw d hd u v s hD
    exact distant_phase hm ht hd f hw s (filter_subset _ _) (.inr (.inl (le_of_not_gt hD)))
  exact distant_phase hm ht hd f hw s (filter_subset _ _) (.inl hn)

theorem statement_of_close (hc : CloseEstimate) : Statement :=
  statement_of_degree (degree_of_close hc)

end
end
end Sudoku.Rect.Stack
