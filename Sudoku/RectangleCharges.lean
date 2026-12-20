module

public import Sudoku.RectanglePadding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charges for single and double requests in an arbitrary stack mask -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Network.Letters
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {z : Array m k} {c : Centre m k}

def singles (q : Mask m) := univ.filter fun s ↦ (Network.active q s).card = 1

def rebate (m a : ℕ) : ℝ := if a = 1 then 1 / √m else 1

theorem rebate_nn (m a : ℕ) : 0 ≤ rebate m a := by unfold rebate; split <;> positivity

theorem rebate_prod (q : Mask m) :
    ∏ s, rebate m (Network.active q s).card = (1 / √m)^(singles q).card := by
  rw [singles,← prod_const,prod_filter]
  rfl

theorem pair_charge {C : ℝ} (hC : 120000000 ≤ C) {i j : Fin m} (hij : i ≠ j)
    (v : Fin m → Fin m) :
    10^14 * ticket (v i) (v j) / (m:ℝ)^3 ≤
      (C / m)^2 * soloProduct (fun _ ↦ 1 / √m) {i,j} v := by
  have hm := Fin.pos i
  have hn : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh : (2:ℝ)*10^14 ≤ C^2 := by nlinarith
  by_cases hv : v i = v j
  · rw [solo_pair (by simpa : i ∉ ({j} : Finset _)) (mem_singleton_self j) hv.symm]
    simp only [ticket,ite_eq_left hv,erase_singleton,soloProduct,solos,filter_empty,prod_empty,
      mul_one,div_pow]
    field_simp
    linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg m)]
  have hs : solos {i,j} v = {i,j} := by
    apply filter_true_of_mem
    intro t ht l hl e
    simp only [mem_insert,mem_singleton] at ht hl
    rcases ht with rfl | rfl <;> rcases hl with rfl | rfl <;> simp_all
  rw [soloProduct,hs,prod_pair hij,← sq,div_pow (1:ℝ),one_pow,sq_sqrt (Nat.cast_nonneg m)]
  simp only [ticket,ite_eq_right hv,add_zero,mul_one,div_pow]
  field_simp
  linarith

def slotMap (hk : k ≤ m) : Fin k ↪ Fin m :=
  ⟨fun i ↦ splitRows hk (.inl i),fun _ _ he ↦ Sum.inl.inj ((splitRows hk).injective he)⟩

theorem active_left (hk : k ≤ m) (p : Marks m k) (s : Symbol m) (i : Fin k) :
    slotMap hk i ∈ Network.active (pad hk p) s ↔ s ∈ p i := by
  simp only [Network.active,mem_filter,mem_univ,true_and]
  exact (pad_left hk p i).symm ▸ Iff.rfl

theorem active_range (hk : k ≤ m) (p : Marks m k) (s : Symbol m) {j : Fin m}
    (hj : j ∈ Network.active (pad hk p) s) : ∃ i, slotMap hk i = j := by
  obtain ⟨i,rfl⟩ := (splitRows hk).surjective j
  cases i with
  | inl i => exact ⟨i,rfl⟩
  | inr i => simp [Network.active] at hj

def chosen (d : Fin m) (q : Mask m) (u : Network.Labels m) (s : Symbol m) :=
  if h : (Network.active q s).Nonempty then requests u s h.choose else d

theorem small_charge (hk : k ≤ m) (d : Fin m) {C : ℝ} (hC : 120000000 ≤ C)
    (h₁ : SingleBound f z c 120000000) (h₂ : PairBound f z c)
    (σ : BoxOrder m h) (p : Marks m k) (u : Network.Labels m) (s : Symbol m)
    (ha : (Network.active (pad hk p) s).card ≤ 2) :
    ‖markRatio (permuted f σ) z c p (front hk u) s‖ ≤
      ((C / m)^(Network.active (pad hk p) s).card *
        rebate m (Network.active (pad hk p) s).card *
        soloProduct (fun _ ↦ 1 / √m) (Network.active (pad hk p) s) (requests u s)) *
        if s ∈ singles (pad hk p) then penalty (permuted f σ) s (chosen d (pad hk p) u s)
          else 1 := by
  let I := Network.active (pad hk p) s
  have hm := Fin.pos d
  have hp : s ∈ singles (pad hk p) ↔ I.card = 1 := by simp [singles,I]
  have ht : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by unfold I; omega
  unfold I at ht hp
  rcases ht with h0 | h1 | h2
  · have he := card_eq_zero.mp h0
    rw [ite_eq_right (mt hp.mp (by omega)),he]
    simp only [card_empty,pow_zero,rebate,zero_ne_one,ite_false,soloProduct,solos,
      filter_empty,prod_empty,mul_one]
    apply unmarked_ratio
    intro i hi
    have hi' := (active_left hk p s i).mpr hi
    rw [he] at hi'
    exact notMem_empty _ hi'
  · obtain ⟨j,hj⟩ := card_eq_one.mp h1
    obtain ⟨i,rfl⟩ := active_range hk p s (show j ∈ I by simp [I,hj])
    have ht (l) : s ∈ p l ↔ l = i := by
      rw [← active_left hk p s l,hj,mem_singleton,(slotMap hk).injective.eq_iff]
    have he : chosen d (pad hk p) u s = ((front hk u i).val s) := by
      have hn : (Network.active (pad hk p) s).Nonempty := card_pos.mp (by omega)
      rw [chosen,dite_eq_left hn,mem_singleton.mp (show hn.choose ∈ {slotMap hk i} by
        rw [← hj]; exact hn.choose_spec)]
      rfl
    apply (h₁ σ p _ s i ht).trans
    rw [ite_eq_left (hp.mpr h1),he,hj,card_singleton,pow_one,rebate,ite_eq_left rfl]
    have hu : solos {slotMap hk i} (requests u s) = {slotMap hk i} := by simp [solos]
    rw [soloProduct,hu,prod_singleton,mul_assoc (C / m),← sq,div_pow,one_pow,
      sq_sqrt (Nat.cast_nonneg m)]
    apply mul_le_mul_of_nonneg_right _ (penalty_nonneg ..)
    field_simp
    exact hC
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp h2
  obtain ⟨i,rfl⟩ := active_range hk p s (show a ∈ I by simp [I,he])
  obtain ⟨j,rfl⟩ := active_range hk p s (show b ∈ I by simp [I,he])
  have ht (l) : s ∈ p l ↔ l = i ∨ l = j := by
    rw [← active_left hk p s l,he,mem_insert,mem_singleton,
      (slotMap hk).injective.eq_iff,(slotMap hk).injective.eq_iff]
  apply (h₂ σ p _ s i j (fun e ↦ hab (congrArg _ e)) ht).trans
  rw [ite_eq_right (mt hp.mp (by omega)),mul_one,h2,rebate,ite_eq_right (by decide : 2 ≠ 1),mul_one,he]
  exact pair_charge hC hab (requests u s)

end
end
end Sudoku.Rect.Stack
