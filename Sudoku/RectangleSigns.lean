module

public import Sudoku.RectangleThin
public import Sudoku.RectangleMarked
public import Sudoku.ThinFourier
import Mathlib.Tactic.FieldSimp

/-! # Project out the forbidden letter by two unitary sign choices -/

namespace Sudoku.Rect.ThinStack
@[expose] public section
open Compression Matrix Finset Real
open scoped Classical
noncomputable section
variable {m k h : ℕ} {γ η : ℝ}

def signed (f : Placement m h) (s : Symbol m) (b : Bool) (j : Fin m) : ℂ :=
  if permits f s j then 1 else if b then -1 else 1

theorem signs (f : Placement m h) (s : Symbol m) (a : Fin k ↪ Fin m) :
    (∑ b, ∏ i, signed f s b (a i)) =
      if ∀ i, permits f s (a i) then (2:ℂ) else 0 := by
  split
  · rename_i ha
    simp [signed,ha]
  rename_i hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have he : ∀ j ∈ univ.erase i, permits f s (a j) := by
    intro j hj p hp h
    apply (mem_erase.mp hj).1
    unfold permits at hi
    push Not at hi
    obtain ⟨q,hq,h'⟩ := hi
    obtain rfl := f.injective (hp.trans hq.symm)
    exact a.injective (h.trans h'.symm)
  rw [Fintype.sum_bool,← mul_prod_erase _ _ (mem_univ i),
    prod_eq_one (fun j hj ↦ show signed f s true (a j) = 1 by simp [signed,he j hj])]
  simp [signed,hi]

def twist (A : Maps m k) (z : Fin k → Fin m → ℂ) : Maps m k :=
  fun i ↦ A i * diagonal (z i)

theorem twist_thin {A : Maps m k} (ha : ∀ i, Thin γ (A i))
    {z : Fin k → Fin m → ℂ} (hz : ∀ i j, ‖z i j‖ = 1) (i : Fin k) :
    Thin γ (twist A z i) := by
  apply (ha i).right
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
  have he (j) : z i j * star (z i j) = 1 := by
    rw [Complex.star_def,Complex.mul_conj',hz]
    simp
  simp only [Pi.star_apply,he,diagonal_one]

def allowedImage (f : Placement m h) (s : Symbol m) (A : Maps m k) (y : Output m k) :=
  (∑ a : Fin k ↪ Allowed f s, ∏ i, A i (y i) (a i).val) / Fintype.card (Fin k ↪ Fin m)

theorem allowed_average (f : Placement m h) (s : Symbol m) (A : Maps m k) (y : Output m k) :
    allowedImage f s A y =
      (Fintype.card Bool : ℂ)⁻¹ * ∑ b, injectImage (twist A (fun _ ↦ signed f s b)) y := by
  let e (a : Fin k ↪ Allowed f s) := a.trans (Function.Embedding.subtype _)
  have hi : Function.Injective e := by
    intro a b he
    exact DFunLike.ext _ _ fun i ↦ Subtype.ext (DFunLike.congr_fun he i)
  simp only [injectImage,twist,mul_diagonal,prod_mul_distrib,← sum_div,← mul_div_assoc,
    Fintype.card_bool,Nat.cast_ofNat,allowedImage]
  congr 1
  rw [sum_comm,Finset.mul_sum]
  apply Fintype.sum_of_injective e hi
  · intro a ha
    have hn : ¬ ∀ i, permits f s (a i) := fun h ↦
      ha ⟨⟨fun i ↦ ⟨a i,h i⟩,fun _ _ he ↦ a.injective (congrArg Subtype.val he)⟩,rfl⟩
    rw [← Finset.mul_sum,signs,ite_eq_right hn,mul_zero,mul_zero]
  intro a
  have hh : ∀ i, permits f s (e a i) := fun i ↦ (a i).property
  rw [← Finset.mul_sum,signs,ite_eq_left hh,mul_comm _ (2:ℂ),
    inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  rfl

theorem allowed_bound (hb : Budget m γ η) (hk : 0 < k) (hm : k ≤ m) (hg : 1 ≤ m * γ^2)
    (f : Placement m h) (s : Symbol m) {A : Maps m k} (ha : ∀ i, Thin γ (A i)) :
    (m:ℝ)^k * lengthSq (allowedImage f s A) ≤ exp (η*m) := by
  apply length_average (fun b ↦ injectImage (twist A (fun _ ↦ signed f s b))) _
    (allowed_average f s A) _ _ (by positivity)
  intro b
  apply injection_bound hb hk hm hg (twist_thin ha _)
  intro i j
  unfold signed
  split_ifs <;> simp

theorem card_ratio (hm : k < m) (f : Placement m h) (s : Symbol m) :
    Fintype.card (Fin k ↪ Fin m) ≤ m * Fintype.card (Fin k ↪ Allowed f s) := by
  have hp : 0 < m := by omega
  rw [Fintype.card_embedding_eq,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_fin,allowed_card]
  split
  · have he := Nat.succ_descFactorial_succ (m-1) k
    rw [Nat.sub_add_cancel hp,Nat.descFactorial_succ] at he
    rw [← he]
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact Nat.le_mul_of_pos_left _ hp

def phaseImage (f : Placement m h) (s : Symbol m) (z : Array m k) (A : Maps m k)
    (y : Output m k) :=
  factor f s (Stack.modify z fun i j ↦ A i (y i) j)

def relative (z : Array m k) (i : Fin k) (j : Fin m) := z (some i,j) / z (none,j)

theorem phase_image (f : Placement m h) (s : Symbol m) {z : Array m k} (hz : ∀ e, ‖z e‖ = 1)
    (A : Maps m k) (y : Output m k) :
    phaseImage f s z A y =
      (∏ j : Allowed f s, z (none,j.val)) *
      (Fintype.card (Fin k ↪ Fin m) : ℂ) / Fintype.card (Fin k ↪ Allowed f s) *
      allowedImage f s (twist A (relative z)) y := by
  let w : Array m k := fun e ↦ z (none,e.2)
  let L := fun i j ↦ A i (y i) j * relative z i j
  have he : Stack.modify z (fun i j ↦ A i (y i) j) = Stack.modify w L := by
    funext e
    rcases e with ⟨_|i,j⟩
    · rfl
    have hn : z (none,j) ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
    simp only [Stack.modify,w,L,relative]
    field_simp
  have hw (a : Fin k ↪ Allowed f s) :
      monomial w (entry a) = ∏ j : Allowed f s, z (none,j.val) := by
    rw [entry_product]
  by_cases hp : Nonempty (Fin k ↪ Fin m)
  · have hn : (Fintype.card (Fin k ↪ Fin m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [phaseImage,he,factor,Stack.modify_entry,hw,← Finset.mul_sum,
      allowedImage,twist,mul_diagonal,L]
    rw [div_mul_div_comm,mul_assoc,mul_comm (Fintype.card (Fin k ↪ Fin m) : ℂ),
      ← mul_assoc,mul_div_mul_right _ _ hn]
  have : IsEmpty (Fin k ↪ Allowed f s) := not_nonempty_iff.mp fun ⟨a⟩ ↦
    hp ⟨a.trans (Function.Embedding.subtype _)⟩
  simp [phaseImage,factor,allowedImage]

theorem phase_bound (hb : Budget m γ η) (hk : 0 < k) (hm : k < m) (hg : 1 ≤ m * γ^2)
    (f : Placement m h) (s : Symbol m) {z : Array m k} (hz : ∀ e, ‖z e‖ = 1)
    {A : Maps m k} (ha : ∀ i, Thin γ (A i)) :
    (m:ℝ)^k * lengthSq (phaseImage f s z A) ≤ (m:ℝ)^2 * exp (η*m) := by
  have ht := allowed_bound hb hk hm.le hg f s
    (twist_thin ha (z := relative z) (by intro i j; simp [relative,hz]))
  have hn : 0 < Fintype.card (Fin k ↪ Allowed f s) := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,allowed_card,Nat.descFactorial_pos]
    split <;> omega
  have hr : (Fintype.card (Fin k ↪ Fin m) : ℝ) / Fintype.card (Fin k ↪ Allowed f s) ≤ m :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast card_ratio hm f s)
  simp only [lengthSq,phase_image f s hz,norm_mul,norm_div,norm_prod,hz,prod_const_one,
    one_mul,Complex.norm_natCast,mul_pow,← Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hr 2) ht
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

end
end
end Sudoku.Rect.ThinStack
