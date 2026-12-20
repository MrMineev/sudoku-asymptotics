module

public import Sudoku.RectangleRegion
public import Sudoku.ExceptionalSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaling before removing any forbidden column

Unfold the dummy row into `m-k` equal rows. A square scaling automatically
gives all these rows the same multiplier, so it acts on the original array.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k K : ℕ} {ρ δ L : ℝ} {z : Array m k}

def unfoldRows (b : Fin k ↪ Fin m) (z : Array m k) : Cell m → ℂ :=
  fun e ↦ z (slot b e.1,e.2)

theorem slot_count (b : Fin k ↪ Fin m) (r) : freq (slot b) r = copies m r := by
  cases r with
  | none => rw [freq_none,Fintype.card_fin,copies]
  | some i => rw [freq_slot,copies]

theorem slot_onto (hk : k < m) (b : Fin k ↪ Fin m) (r) : ∃ i, slot b i = r := by
  have hp : 0 < freq (slot b) r := by
    rw [slot_count]
    cases r <;> simp [copies,hk]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hp
  exact ⟨i.val,i.property⟩

theorem Disc.unfold_bound (hz : Disc ρ K z) (hr : 0 ≤ ρ) (hk : k < m)
    (b : Fin k ↪ Fin m) : LineBound (unfoldRows b z - 1) (ρ + 6*K/m) := by
  have ht (x : Fin m → Index m k)
      (hx : ∀ e, freq x e ≤ copies m e.1) :
      ∑ i, ‖z (x i) - 1‖ ≤ (m:ℝ) * (ρ + 6*K/m) := by
    simpa only [Fintype.card_fin] using hz.line (by omega) hr x (fun e ↦ by
      rw [Fintype.card_fin]; exact Nat.mul_le_mul (by omega) (hx e))
  constructor
  · intro i
    apply ht (fun j ↦ (slot b i,j))
    intro e
    refine (freq_map_le _ Prod.snd e).trans ?_
    change freq (fun j : Fin m ↦ j) e.2 ≤ _
    rw [freq_sum]
    cases e.1 <;> simp [copies]
    omega
  · intro j
    apply ht (fun i ↦ (slot b i,j))
    intro e
    exact (freq_map_le _ Prod.fst e).trans_eq (slot_count b e.1)

theorem gauge_apply (a : Line m k → ℂ) (z : Array m k) (e : Index m k) :
    gauge a z e = z e * a (.inl e.1) * a (.inr e.2) := by
  simp only [gauge,Fintype.prod_sum_type,through,mul_assoc]
  rw [prod_eq_single e.1,prod_eq_single e.2]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem Invariant.gauge_eq {F : Array m k → ℂ} (hf : Invariant F)
    (a : Line m k → ℂ) (ha : ∀ l, a l ≠ 0) (z : Array m k) : F (gauge a z) = F z := by
  suffices ∀ T : Finset (Line m k), F (fun e ↦ z e * ∏ l ∈ T,
      if through l e then a l else 1) = F z from this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert l T hl ih =>
    refine Eq.trans ?_ ((hf l _ (ha l) _).trans ih)
    apply congrArg F
    funext e
    simp only [shift,prod_insert hl,mul_assoc]
    rw [mul_comm (if through l e then a l else 1)]

structure Centred (z : Array m k) (L : ℝ) : Prop where
  near : ∀ e, ‖z e - 1‖ ≤ L
  rows : ∀ r, ∑ j, (z (r,j) - 1) = 0
  cols : ∀ j, ∑ r, (copies m r:ℂ) * (z (r,j) - 1) = 0
  rowBudget : ∀ r, ∑ j, ‖z (r,j) - 1‖ ≤ (m:ℝ)/8192
  colBudget : ∀ j, ∑ r, (copies m r:ℝ) * ‖z (r,j) - 1‖ ≤ (m:ℝ)/8192

theorem sum_freq {A I R : Type} [Fintype A] [Fintype I] [DecidableEq I] [Semiring R]
    (x : A → I) (g : I → R) : (∑ a, g (x a)) = ∑ i, (freq x i:R)*g i := by
  simp only [freq_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
  rw [sum_comm]
  simp

private theorem same_factor {w : Cell m → ℂ} {a c : Fin m → ℂ} (hs : Scaled w δ a c)
    (hm : 0 < m) {i j : Fin m} (he : ∀ l, w (i,l) = w (j,l)) : a i = a j := by
  have ht (r) : a r * ∑ l, w (r,l) * c l = (m:ℂ) := by
    have hr := hs.rows r
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      sub_eq_zero] at hr
    rw [← hr,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by unfold rescale; ring
  have hi := ht i
  simp_rw [he] at hi
  exact mul_right_cancel₀ (right_ne_zero_of_mul (show a j * ∑ l, w (j,l) * c l ≠ 0 by
    rw [ht]; exact Nat.cast_ne_zero.mpr hm.ne')) (hi.trans (ht j).symm)

theorem scale_array (hk : k < m) (hd : 0 ≤ δ) (hs : δ ≤ 1/100000)
    (b : Fin k ↪ Fin m) (hb : LineBound (unfoldRows b z - 1) δ)
    (hn : ∀ e, ‖z e - 1‖ ≤ L) :
    ∃ a, (∀ l, a l ≠ 0) ∧ (∀ l, ‖a l‖ ≤ 5/4) ∧ Centred (gauge a z) (2*L + 9*δ) := by
  have hm := Nat.zero_lt_of_lt hk
  obtain ⟨p,q,h⟩ := scale_lines hm hd (by linarith) hb
  choose i hi using slot_onto hk b
  let a : Line m k → ℂ := Sum.elim (fun r ↦ p (i r)) q
  have he (r j) : gauge a z (slot b r,j) = rescale (unfoldRows b z) p q (r,j) := by
    have hp : p (i (slot b r)) = p r :=
      same_factor h hm fun _ ↦ by simp [unfoldRows,hi]
    simp [gauge_apply,rescale,unfoldRows,a,hp]
  have ht (l) : ‖a l - 1‖ ≤ 4*δ := by
    cases l with
    | inl r => exact h.left (i r)
    | inr j => exact h.right j
  have hu (x : Fin m → Cell m) (hx : ∑ j, ‖unfoldRows b z (x j) - 1‖ ≤ (m:ℝ)*δ) :
      ∑ j, ‖rescale (unfoldRows b z) p q (x j) - 1‖ ≤ (m:ℝ)/8192 := by
    refine (sum_le_sum (s := univ) fun j _ ↦ h.deviation (by linarith) (x j)).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]
  refine ⟨a,?_,?_,⟨?_,?_,?_,?_,?_⟩⟩
  · intro l hl
    have := ht l
    simp [hl] at this
    linarith
  · intro l
    exact (norm_le_norm_sub_add _ 1).trans (by rw [norm_one]; linarith [ht l])
  · rintro ⟨r,j⟩
    obtain ⟨u,rfl⟩ := slot_onto hk b r
    rw [he]
    exact (h.deviation (by linarith) _).trans (by unfold unfoldRows; linarith [hn (slot b u,j)])
  · intro r
    obtain ⟨u,rfl⟩ := slot_onto hk b r
    simp_rw [he]; exact h.rows u
  · intro j
    simp_rw [← slot_count b,← sum_freq (slot b) (fun r ↦ gauge a z (r,j) - 1),he]
    exact h.cols j
  · intro r
    obtain ⟨u,rfl⟩ := slot_onto hk b r
    simp_rw [he]; exact hu (fun j ↦ (u,j)) (hb.rows u)
  · intro j
    simp_rw [← slot_count b,← sum_freq (slot b) (fun r ↦ ‖gauge a z (r,j) - 1‖),he]
    exact hu (fun u ↦ (u,j)) (hb.cols j)

end
end
end Sudoku.Rect
