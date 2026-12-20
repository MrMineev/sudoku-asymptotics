module

public import Sudoku.HitSum

/-! # Stability of the letter estimates under deletion

The marked columns are scaled so off-spike entries have modulus at most
one. Reserve two units of the column sum bound per remaining mark.
-/

namespace Sudoku.Network.Plan
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {w h K d : ℝ}

def variation (A : Square ℂ n) (y : Fin n) :=
  ∑ l, ∑ r, ‖A y l - A r l‖

structure Control (P : Plan n) (A B : Square ℂ n) (w h K d : ℝ) : Prop
    extends P.Scale w h K where
  base : ∀ i j, ‖A i j‖ ≤ K
  change : Replaces A B P.marks (K*w)
  off : ∀ {i j}, P.link i j → ∀ r, r ≠ i → ‖B r j‖ ≤ 1
  cross : ∀ {i j}, P.link i j → ∀ l ∈ P.marks, l ≠ j → ‖B i l‖ ≤ 1
  margin : ∀ {i j}, P.link i j →
    ‖∑ r, B r j‖ + (2*P.marks.card + d) ≤ K*w*P.gain j
  small : ∀ {i j}, P.link i j → variation A i ≤ K*w^2*P.gain j

theorem skip_sum_le (i : Fin (n+1)) (f : Fin (n+1) → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ r, f (skip i r) ≤ ∑ r, f r := by
  rw [sum_skip i f]
  exact le_add_of_nonneg_left (hf i)

theorem variation_minor (A : Square ℂ (n+1)) (i j : Fin (n+1)) (y : Fin n) :
    variation (minor A i j) y ≤ variation A (skip i y) := by
  unfold variation
  apply le_trans _ (skip_sum_le j _ (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _))
  exact sum_le_sum fun l _ ↦ skip_sum_le i (fun a ↦ ‖A (skip i y) (skip j l) - A a (skip j l)‖)
    (fun _ ↦ norm_nonneg _)

variable {P : Plan (n+1)} {A B : Square ℂ (n+1)}

theorem Control.drop (s : P.Control A B w h K d) (i j : Fin (n+1)) {d' : ℝ}
    (hd : 2*((P.drop i j).marks.card : ℝ) + d' + 1 ≤ 2*P.marks.card + d) :
    (P.drop i j).Control (minor A i j) (minor B i j) w h K d' where
  pos := s.pos
  low := s.low
  high := s.high
  large := s.large
  size := le_trans (by simp) s.size
  few := (Nat.cast_le.mpr (P.drop_card i j)).trans s.few
  floor l := s.floor (skip j l)
  base r l := s.base (skip i r) (skip j l)
  change := s.change.minor i j
  off e r hr := s.off e (skip i r) (fun he ↦ hr (skip_inj i he))
  cross e l hl he := s.cross e (skip j l) ((P.mem_drop i j l).mp hl)
    (fun hh ↦ he (skip_inj j hh))
  margin := by
    intro y l e
    have he : P.link (skip i y) (skip j l) := e
    have hs := s.margin he
    have ht : ∑ r, minor B i j r l = (∑ r, B r (skip j l)) - B i (skip j l) := by
      rw [sum_skip i (fun r ↦ B r (skip j l)),add_sub_cancel_left]
      rfl
    rw [ht]
    change _ ≤ K*w*P.gain (skip j l)
    linarith [norm_sub_le (∑ r, B r (skip j l)) (B i (skip j l)),
      s.off he i (skip_ne i y).symm]
  small := by
    intro y l e
    exact (variation_minor A i j y).trans (s.small e)

theorem Control.first (s : P.Control A B w h K 0) (i j : Fin (n+1)) (hj : j ∈ P.marks)
    {d' : ℝ} (hd : d' ≤ 1) :
    (P.drop i j).Control (minor A i j) (minor B i j) w h K d' := by
  apply s.drop
  have he : P.marks.card = (P.drop i j).marks.card + 1 := remaining_card hj
  rw [he,Nat.cast_add,Nat.cast_one]
  linarith

theorem Control.second (s : P.Control A B w h K 1) (i j : Fin (n+1)) :
    (P.drop i j).Control (minor A i j) (minor B i j) w h K 0 := by
  apply s.drop
  linarith [Nat.cast_le (α := ℝ) |>.mpr (P.drop_card i j)]

theorem Control.variation_bound (s : P.Control A B w h K 0)
    {y j : Fin (n+1)} (e : P.link y j) :
    ∑ r, ∑ l, ‖B y (skip j l) - B (skip y r) (skip j l)‖ *
      ((P.drop y j).fee h r l / (P.drop y j).rate h l) ≤ 7*K^2*w^2*P.gain j := by
  have t := s.first y j (P.marked e) (le_refl 1)
  have hu (l) (hl : l ∈ (P.drop y j).marks) : ‖B y (skip j l)‖ ≤ 1 :=
    s.cross e _ ((P.mem_drop _ _ _).mp hl) (skip_ne j l)
  have hv (l) (hl : l ∉ (P.drop y j).marks) (r) : B r (skip j l) = A r (skip j l) :=
    s.change.1 _ (fun h ↦ hl ((P.mem_drop _ _ _).mpr h)) r
  apply variation_sum t.toScale (s.floor j) _ (fun _ _ ↦ norm_nonneg _)
  · intro r l hr
    obtain ⟨k,hk,he⟩ := hr
    rw [two_mul]
    apply norm_sub_le_of_le
    · by_cases hl : l ∈ (P.drop y j).marks
      · exact (hu l hl).trans s.large
      rw [hv l hl]
      exact s.base _ _
    · by_cases hl : l ∈ (P.drop y j).marks
      · exact (t.cross he l hl (Ne.symm hk)).trans s.large
      rw [hv l hl]
      exact s.base _ _
  · intro l hl
    apply (sum_le_sum fun r _ ↦ norm_sub_le _ _).trans
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hm : ∑ r, ‖B (skip y r) (skip j l)‖ ≤ K*w := t.change.2 l hl
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (hu l hl),t.size]
  · apply le_trans _ (s.small e)
    unfold variation
    apply le_trans _ (skip_sum_le j _ (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (P.drop y j).marksᶜ)
      (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _))
    apply sum_le_sum
    intro l hl
    simp only [hv l (mem_compl.mp hl)]
    exact skip_sum_le y (fun a ↦ ‖A y (skip j l) - A a (skip j l)‖) (fun _ ↦ norm_nonneg _)

end
end
end Sudoku.Network.Plan
