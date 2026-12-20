module

public import Sudoku.RectangleColours
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two applications of letter cancellation on a single recorded word -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Network.Letters Function
open SymbolAction (Positions)
open Network.Disc (mem_cube unused grouped_paint leg leg_l1 leg_zero fresh_bound)
open scoped Classical
noncomputable section
variable {m : ℕ} {S : Positions m} {s : Symbol m} {d : Fin m}

theorem grouped_strip (hs : s ∉ S) {u : Word m} (hu : u s = d) (v : Word m) :
    (∑ a, Letters.grouped d (insert s S) (update u s a) v)^2 ≤
      4 * S.card * ∑ a, Letters.grouped d (insert s S) (update u s a) v ^ 2 := by
  let W := S.image u
  let F (a) := Letters.grouped d (insert s S) (update u s a) v
  have he : ∑ b ∈ Wᶜ, F b ≤ ∑ b ∈ W, F b := by
    rcases Wᶜ.eq_empty_or_nonempty with h | ⟨a,ha⟩
    · rw [h,sum_empty]; exact sum_nonneg fun _ _ ↦ grouped_nn ..
    apply le_trans _ (fresh_bound hs hu v (mem_compl.mp ha))
    rw [← nsmul_eq_mul,← sum_const]
    apply le_of_eq
    apply sum_congr rfl
    intro b hb
    unfold F
    rw [← unused (mem_compl.mp ha) (mem_compl.mp hb),grouped_paint]
  have ht : (∑ b ∈ W, F b)^2 ≤ S.card * ∑ b, F b ^ 2 :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (Nat.cast_le.mpr card_image_le)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _))
      (by positivity) (by positivity))
  change (∑ a, F a)^2 ≤ 4*S.card * ∑ a, F a ^ 2
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ grouped_nn ..)
    (show ∑ a, F a ≤ 2 * ∑ a ∈ W, F a by rw [← sum_add_sum_compl W F]; linarith) 2).trans
  rw [mul_pow]
  linarith

theorem cube_count (d : Fin m) (S : Positions m) : ((cube d S).card:ℝ) = (m:ℝ)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [cube_empty]
  | @insert s S hs ih =>
    have he := cube_sum hs d (fun _ ↦ (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one,ih] at he
    rw [he,card_insert_of_notMem hs,pow_succ]

theorem strip_total (hs : s ∉ S) (F : Word m → ℝ) (h0 : ∀ u ∉ cube d (insert s S), F u = 0)
    (he : ∀ u : Word m, u s = d →
      (∑ a, F (update u s a))^2 ≤ 4*S.card * ∑ a, F (update u s a)^2) :
    ∑ u, F u ≤ √(4*S.card * (m:ℝ)^S.card) * √(∑ u, F u^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    ← sum_subset (subset_univ (cube d (insert s S))) (fun u _ hu ↦ h0 u hu),
    ← sum_subset (subset_univ (cube d (insert s S))) (f := fun u ↦ F u ^ 2)
      (fun u _ hu ↦ by simp [h0 u hu]),cube_sum hs,cube_sum hs]
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [cube_count]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum fun u hu ↦ he u (mem_cube.mp hu s hs)) (by positivity)).trans_eq
  rw [← mul_sum]
  ring

theorem grouped_symm (d : Fin m) (S : Positions m) (u v : Word m) :
    Letters.grouped d S u v = Letters.grouped d S v u := by
  unfold Letters.grouped
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by simp [rowGram,mul_comm]

theorem gram_l1 (d : Fin m) (hs : s ∉ S) :
    ∑ x, ∑ y, |rowGram (insert s S) x y| ≤
      4 * S.card * (m:ℝ)^S.card * ((m * exp 1)^(insert s S).card *
        rowWeight m (insert s S).card) := by
  let T := insert s S
  let A := 4 * S.card * (m:ℝ)^S.card
  have hn : 0 ≤ A := by unfold A; positivity
  have he : (∑ x, ∑ y, |rowGram T x y|) = ∑ v, ∑ u, Letters.grouped d T u v := by
    unfold Letters.grouped inputs
    conv_rhs => enter [2,v]; rw [sum_fiberwise]
    conv_rhs => rw [sum_comm]
    simp_rw [sum_fiberwise]
  have hv (v : Word m) : ∑ u, Letters.grouped d T u v ≤ √A * leg d T v := by
    have h0 (u) (hu : u ∉ cube d T) : Letters.grouped d T u v = 0 := by
      have hem : inputs d T u = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        apply hu
        rw [← (mem_filter.mp hx).2]
        exact mem_cube.mpr fun t ht ↦ by simp [trim,ht]
      simp [Letters.grouped,hem]
    apply (strip_total hs _ h0 (fun _ hu ↦ grouped_strip hs hu v)).trans_eq
    simp only [leg,grouped_symm d T v,A]
  have ht := strip_total (d := d) hs (leg d T) (fun _ hu ↦ leg_zero hu)
    (fun _ hu ↦ leg_l1 hs hu)
  rw [he]
  apply (sum_le_sum fun v _ ↦ hv v).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)).trans
  rw [← mul_assoc,mul_self_sqrt hn]
  simp only [leg,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ hn
  apply (grouped_bound d T (by positivity) (copies_lower (Fin.pos d) T)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_sq_le_sq _ (by unfold rowWeight; positivity)
  rw [rowWeight,← pow_mul,mul_comm _ 2,pow_mul,sq_sqrt (by positivity)]
  exact Agreement.projected_bound d T

def leafRate := 4 * √(3 * exp 1 ^ 2)

theorem row_rebate {j : ℕ} (hm : 0 < m) (hj : j+1 ≤ m^2) :
    j * rowWeight m (j+1) ≤ leafRate ^ (j+1) / m := by
  by_cases hz : j = 0
  · rw [hz,Nat.cast_zero,zero_mul]; unfold leafRate; positivity
  let t := j+1
  have ht : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hl : (t:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hj
  have hu : √((t:ℝ)) / m ≤ 1 := (div_le_one (by positivity)).mpr
    (sqrt_le_iff.mpr ⟨by positivity,hl⟩)
  have hx : √(√((t:ℝ)) / m) ^ t ≤ √((t:ℝ)) / m := by
    apply (pow_le_pow_of_le_one (sqrt_nonneg _) (sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hu⟩)
      (by omega : 2 ≤ t)).trans_eq
    exact sq_sqrt (by positivity)
  have he : (j:ℝ) * √((t:ℝ)) ≤ 4^t := by
    have ha : (t:ℝ) ≤ 2^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    have hb : (j:ℝ) ≤ (t:ℝ) := by exact_mod_cast (show j ≤ t by omega)
    have hc : √((t:ℝ)) ≤ t := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    apply (mul_le_mul (hb.trans ha) (hc.trans ha) (sqrt_nonneg _) (by positivity)).trans_eq
    rw [← mul_pow]; norm_num
  change (j:ℝ) * rowWeight m t ≤ leafRate^t / m
  rw [rowWeight,mul_div_assoc,sqrt_mul (by positivity),mul_pow,leafRate,mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity))
    (Nat.cast_nonneg _)).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by positivity)) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

def leafBase (D : ℝ) := (D * (exp 1 * 2))^2 * exp 1 * leafRate

theorem leaf_algebra (hm : 0 < m) {j : ℕ} (hj : j+1 ≤ m^2) (D : ℝ) :
    ((D / (m:ℝ)^2 * (exp 1 * 2))^(j+1))^2 *
      (4*j*(m:ℝ)^j * ((m*exp 1)^(j+1)*rowWeight m (j+1))) ≤
      4/(m:ℝ)^2 * (leafBase D / (m:ℝ)^2)^(j+1) := by
  let B := D * (exp 1 * 2)
  apply le_trans (b := (4/m * (B^2 * exp 1 / (m:ℝ)^2)^(j+1)) *
    (j * rowWeight m (j+1)))
  · apply le_of_eq
    rw [show D / (m:ℝ)^2 * (exp 1 * 2) = B / m^2 by unfold B; ring]
    simp only [mul_pow,div_pow,pow_succ (m:ℝ) j]
    field_simp
    ring_nf
  apply (mul_le_mul_of_nonneg_left (row_rebate hm hj) (by positivity)).trans_eq
  change _ = 4/(m:ℝ)^2 * (B^2 * exp 1 * leafRate / (m:ℝ)^2)^(j+1)
  rw [mul_div_right_comm _ leafRate,mul_pow (_ / _) leafRate]
  ring

variable {k h : ℕ} {f : Placement m h} {z : Array m k} {c : Centre m k} {D : ℝ}

theorem SingleBound.mass (hs : SingleBound f z c D) (hm : 0 < m) (hd : 0 ≤ D)
    (i : Fin k) (T : Positions m) (ht : T ≠ ∅) :
    massSq (vector f z c) (singleMask i T) ≤
      4/(m:ℝ)^2 * (leafBase D / (m:ℝ)^2)^T.card := by
  apply (response_l1 _ _ _ (fun _ ↦ rfl) (hs.leaf hd i T)).trans
  obtain ⟨s,hs'⟩ := nonempty_iff_ne_empty.mpr ht
  let S := T.erase s
  have hS : s ∉ S := notMem_erase _ _
  rw [← insert_erase hs',card_insert_of_notMem hS]
  have hcard := SymbolAction.positions_le (insert s S)
  rw [card_insert_of_notMem hS] at hcard
  apply le_trans _ (leaf_algebra hm hcard D)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← card_insert_of_notMem hS]
  apply le_trans _ (gram_l1 ⟨0,hm⟩ hS)
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [singleMask,update_self]
  apply mul_le_of_le_one_right (by positivity)
  apply prod_le_one₀ (fun _ _ ↦ by positivity)
  intro j hj
  simpa [update_of_ne (mem_erase.mp hj).1,emptyMask] using
    gram_row hm (update (emptyMask m k) i (insert s S) j)

theorem SingleBound.sum (hs : SingleBound f z c D) (hm : 0 < m) (hd : 0 ≤ D)
    (i : Fin k) :
    size (smallMarks (leafMasks m i)) (vector f z c) ≤ 2 * √(exp (leafBase D)) / m := by
  let t := leafBase D / (m:ℝ)^2
  have ht : 0 ≤ t := by unfold t leafBase leafRate; positivity
  have he : ∑ S : Positions m, t^S.card ≤ exp (leafBase D) := by
    have hu : (univ : Finset (Positions m)) = (univ : Positions m).powerset := by ext; simp
    have ha := prod_one_add (univ : Positions m) (f := fun _ ↦ t)
    simp only [prod_const,card_univ,Fintype.card_fin] at ha
    rw [hu,← ha]
    apply (pow_le_pow_left₀ (by positivity)
      (show 1 + t ≤ exp t by linarith [add_one_le_exp t]) _).trans_eq
    rw [← exp_nat_mul]
    congr 1
    push_cast
    unfold t
    field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,div_pow,mul_pow,sq_sqrt (exp_pos _).le,
    show (2:ℝ)^2 * exp (leafBase D) / m^2 = 4/(m:ℝ)^2 * exp (leafBase D) by ring]
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _)).trans
  rw [leafMasks,sum_image]
  · apply (sum_le_sum fun S hS ↦ hs.mass hm hd i S (mem_erase.mp (mem_filter.mp hS).1).1).trans
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ pow_nonneg ht _)).trans he
  intro S _ T _ e
  simpa [singleMask] using congrFun e i

end
end
end Sudoku.Rect.Stack
