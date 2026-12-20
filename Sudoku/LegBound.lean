module

public import Sudoku.LegSymmetry
import Mathlib.Algebra.Order.Chebyshev

/-! # A uniform bound on the operator norm of a one-position flattening -/

namespace Sudoku.Network.Disc
@[expose] public section
open Finset Letters Function Equiv Real
open SymbolAction (Positions letters)
open scoped Classical
noncomputable section
variable {m : ℕ} {S : Positions m} {s : Symbol m} {d : Fin m}

theorem mem_cube {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    {A : Finset α} {b : β} {u : α → β} : u ∈ cube b A ↔ ∀ t ∉ A, u t = b := by
  simp [cube]

def signed (d : Fin m) (S : Positions m) (u : Word m) (y : X m) :=
  ∑ x ∈ inputs d S u, rawGram S x y

theorem signed_trim (x y : X m) :
    signed d S (trim d S x) y = (copies S x).card * rawGram S x y := by
  rw [signed,trim_inputs,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun z hz ↦ by simp only [rawGram,component_local S (mem_filter.mp hz).2]

theorem signed_abs (u : Word m) (y : X m) :
    |signed d S u y| = (inputs d S u).card * grouped d S u (trim d S y) := by
  rcases (inputs d S u).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · simp [signed,h]
  rw [← (mem_filter.mp hx).2,signed_trim,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    trim_inputs,grouped_trim]

theorem signed_paint (σ : Perm (Fin m)) (u : Word m) (y : X m) :
    signed d S (paint S σ u) y = signed d S u y := by
  rcases (inputs d S u).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · have he : inputs d S (paint S σ u) = ∅ := card_eq_zero.mp (by rw [paint_inputs,h,card_empty])
    simp [signed,he,h]
  have he := paint_inputs σ S d (trim d S x)
  rw [← paint_trim,trim_inputs,trim_inputs] at he
  rw [← (mem_filter.mp hx).2,← paint_trim,signed_trim,signed_trim,he,raw_letters]

theorem unused {u : Word m} {a b : Fin m} (ha : a ∉ S.image u) (hb : b ∉ S.image u) :
    paint (insert s S) (swap a b) (update u s a) = update u s b := by
  funext t
  by_cases ht : t = s
  · simp [paint,ht]
  by_cases hr : t ∈ S
  · simp only [paint,mem_insert,ht,hr,or_true,ite_true,update_of_ne ht]
    exact swap_apply_of_ne_of_ne (fun h ↦ ha (mem_image.mpr ⟨t,hr,h⟩))
      (fun h ↦ hb (mem_image.mpr ⟨t,hr,h⟩))
  simp [paint,ht,hr]

theorem fresh_bound (hs : s ∉ S) {u : Word m} (hu : u s = d) (v : Word m)
    {a : Fin m} (ha : a ∉ S.image u) :
    ((S.image u)ᶜ.card : ℝ) * grouped d (insert s S) (update u s a) v ≤
      ∑ b ∈ S.image u, grouped d (insert s S) (update u s b) v := by
  let U := insert s S
  let W := S.image u
  let N := fun b ↦ (inputs d U (update u s b)).card
  rcases (inputs d U v).eq_empty_or_nonempty with h | ⟨y,hy⟩
  · unfold U at h
    simp [grouped,h]
  rcases (inputs d U (update u s a)).eq_empty_or_nonempty with h | hn
  · rw [show grouped d U (update u s a) v = 0 by simp [grouped,h],mul_zero]
    exact sum_nonneg fun _ _ ↦ grouped_nn ..
  have hN (b) : N b ≤ N a := by
    have hp : 0 < m^2 - S.card := Nat.sub_pos_of_lt
      ((card_lt_card (ssubset_insert hs)).trans_le (SymbolAction.positions_le U))
    apply Nat.le_of_mul_le_mul_left _ hp
    unfold N U
    rw [← inputs_size hs hu,← inputs_size hs hu]
    have hf : (S.filter fun t ↦ u t = a) = ∅ := by
      ext t; simp; exact fun ht he ↦ ha (mem_image.mpr ⟨t,ht,he⟩)
    rw [hf,card_empty,Nat.sub_zero]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  let g := fun b ↦ signed d U (update u s b) y
  have he : ∑ b ∈ Wᶜ, g b = Wᶜ.card * g a := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun b hb ↦ by
      unfold g U
      rw [← unused ha (mem_compl.mp hb),signed_paint]
  have hz : ∑ b ∈ W, g b + Wᶜ.card * g a = 0 := by
    rw [← he,sum_add_sum_compl]
    exact raw_partition hs hu y
  have h1 := abs_sum_le_sum_abs g W
  rw [eq_neg_of_add_eq_zero_left hz,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h1
  rw [← (mem_filter.mp hy).2]
  apply le_of_mul_le_mul_left _ (show 0 < (N a : ℝ) from Nat.cast_pos.mpr (card_pos.mpr hn))
  rw [mul_left_comm,mul_sum]
  unfold g at h1
  simp_rw [signed_abs] at h1
  exact h1.trans (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hN b)) (grouped_nn ..))

theorem leg_l1 (hs : s ∉ S) {u : Word m} (hu : u s = d) :
    (∑ a, leg d (insert s S) (update u s a))^2 ≤
      4 * S.card * ∑ a, leg d (insert s S) (update u s a)^2 := by
  let L := fun a ↦ leg d (insert s S) (update u s a)
  let W := S.image u
  have he : (∑ b ∈ Wᶜ, L b)^2 ≤ S.card * ∑ b, L b ^ 2 := by
    rcases Wᶜ.eq_empty_or_nonempty with h | ⟨a,ha⟩
    · rw [h,sum_empty]; simp; positivity
    have hw : ∑ b ∈ Wᶜ, L b = Wᶜ.card * L a := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun b hb ↦ by
        unfold L
        rw [← unused (mem_compl.mp ha) (mem_compl.mp hb),leg_paint]
    rw [hw,mul_pow]
    simp only [L,leg,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun b v ↦
      (S.card:ℝ) * grouped d (insert s S) (update u s b) v ^ 2)]
    apply sum_le_sum
    intro v _
    rw [← mul_pow,← mul_sum]
    apply (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (grouped_nn ..))
      (fresh_bound hs hu v (mem_compl.mp ha)) 2).trans
    apply sq_sum_le_card_mul_sum_sq.trans
    exact mul_le_mul (Nat.cast_le.mpr card_image_le)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _))
      (by positivity) (by positivity)
  have ht : (∑ b ∈ W, L b)^2 ≤ S.card * ∑ b, L b ^ 2 :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (Nat.cast_le.mpr card_image_le)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _))
      (by positivity) (by positivity))
  change (∑ b, L b)^2 ≤ _
  rw [← sum_add_sum_compl W L]
  change _ ≤ 4 * S.card * ∑ b, L b ^ 2
  nlinarith only [he,ht,sq_nonneg ((∑ b ∈ W, L b) - ∑ b ∈ Wᶜ, L b)]

def strip (d : Fin m) (s : Symbol m) (S : Positions m) (u : Word m) (a : Fin m) :=
  leg d (insert s S) (update u s a)

theorem strip_paint (σ : Perm (Fin m)) (u : Word m) (a : Fin m) :
    strip d s S (paint S σ u) (σ a) = strip d s S u a := by
  have he : update (paint S σ u) s (σ a) = paint (insert s S) σ (update u s a) := by
    funext t
    by_cases h : t = s <;> simp [h,paint]
  rw [strip,he,leg_paint,strip]

theorem strip_flat (hs : s ∉ S) (a : Fin m) :
    m * (∑ u ∈ cube d S, (∑ b, strip d s S u b) * strip d s S u a) ≤
      4 * S.card * rowSize d (insert s S) (leg d (insert s S)) ^ 2 := by
  let L := strip d s S
  let F := fun a ↦ ∑ u ∈ cube d S, (∑ b, L u b) * L u a
  have he (b : Fin m) : F a = F b := by
    let σ := swap a b
    have hp (u) (hu : u ∈ cube d S) : paint S σ u ∈ cube d S :=
      mem_cube.mpr fun t ht ↦ by simp [paint,ht,mem_cube.mp hu t ht]
    have hi (u) : paint S σ (paint S σ u) = u := paint_inverse S σ u
    refine sum_bij' (fun u _ ↦ paint S σ u) (fun u _ ↦ paint S σ u)
      hp hp (fun u _ ↦ hi u) (fun u _ ↦ hi u) ?_
    intro u _
    have hb : L (paint S σ u) b = L u a := by simpa [σ,L] using
      (strip_paint (d := d) (s := s) (S := S) σ u a)
    rw [hb,← Equiv.sum_comp σ (L (paint S σ u))]
    simp only [L,strip_paint]
  have hf : (m:ℝ) * F a = ∑ b, F b := by
    rw [← sum_congr (s₂ := univ) rfl (fun b _ ↦ he b)]
    simp
  rw [hf,rowSize,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),cube_sum hs,mul_sum]
  unfold F
  rw [sum_comm]
  apply sum_le_sum
  intro u hu
  rw [← mul_sum,← sq]
  exact leg_l1 hs (mem_cube.mp hu s hs)

theorem strip_operator (hs : s ∉ S) (f : Fin m → ℝ) :
    m * (∑ u ∈ cube d S, (∑ b, strip d s S u b * f b)^2) ≤
      4 * S.card * rowSize d (insert s S) (leg d (insert s S)) ^ 2 * ∑ b, f b ^ 2 := by
  let L := strip d s S
  have hn (u b) : 0 ≤ L u b := sqrt_nonneg _
  have h (u) : (∑ b, L u b * f b)^2 ≤ (∑ b, L u b) * ∑ b, L u b * f b^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ hn ..)
      (fun _ _ ↦ mul_nonneg (hn ..) (sq_nonneg _)) (fun _ _ ↦ le_of_eq (by ring))
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ h u) (Nat.cast_nonneg _)).trans
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  have ht := strip_flat (d := d) hs a
  rw [mul_sum] at ht
  simp only [← mul_assoc,← sum_mul] at ht ⊢
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

def spread (f : Fin m → ℝ) (a : Fin m) := f a + (∑ b, f b) / m

theorem spread_bound (hm : 0 < m) (f : Fin m → ℝ) :
    ∑ a, spread f a ^ 2 ≤ 4 * (size f)^2 := by
  have h : (∑ a, f a)^2 ≤ (m:ℝ) * ∑ a, f a^2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  rw [size,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  apply (sum_le_sum (s := univ) fun a _ ↦ show spread f a ^ 2 ≤
    2 * f a ^ 2 + 2 * ((∑ b, f b) / m)^2 by
      unfold spread; nlinarith [sq_nonneg (f a - (∑ b, f b) / m)]).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp
  linarith

end
end
end Sudoku.Network.Disc
