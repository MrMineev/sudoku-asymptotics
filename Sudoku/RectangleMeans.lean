module

public import Sudoku.RectangleOuterProduct
public import Sudoku.RectangleScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact cancellation of the uniform parts of the logarithmic derivatives

Summing a direction over the available squares, each divided by its own
side length, is the same as summing over the block lift divided by its
volume. The identities also hold for absolute values of directions.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {R : Type} [Field R] [CharZero R]

theorem inv_size (hm : 2 ≤ m) (f : Placement m h) (s : Symbol m) :
    (size f s:R)⁻¹ = (share f s:R) / ((m:R)*(m-1)) := by
  have hp : (m:R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : (m:R)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  rw [size,allowed_card,share]
  split
  · rw [Nat.cast_sub (by omega),Nat.cast_one]; field_simp
  · rw [Nat.cast_sub (by omega),Nat.cast_one]; field_simp

theorem inverse_sum (hm : 2 ≤ m) (hh : h < m) (f : Placement m h) (c : Fin m) :
    ∑ s ∈ univ.filter (fun s ↦ permits f s c), (size f s:R)⁻¹ = (m:R) := by
  simp_rw [inv_size hm]
  rw [← sum_div,← Nat.cast_sum,share_sum hh,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_sub (by omega),Nat.cast_one]
  have hp : (m:R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : (m:R)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  field_simp

theorem slot_sum (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (b : Draw f k) (e : Index m k) :
    (∑ s ∈ univ.filter (fun s ↦ permits f s e.2),
      (freq (slot (b s)) e.1:R) / size f s) = target m k h e := by
  rcases e with ⟨_|i,c⟩
  · let S := univ.filter (fun s ↦ permits f s c)
    have hs : S.card = m^2-h := by simpa [S] using available f c
    have he (s) : (freq (slot (b s)) none:R) / size f s =
        1 - (k:R)*(size f s:R)⁻¹ := by
      have hl : k ≤ size f s := by rw [size,allowed_card]; split <;> omega
      have hn : (size f s:R) ≠ 0 := Nat.cast_ne_zero.mpr (by
        rw [size,allowed_card]; split <;> omega)
      rw [freq_none,Nat.cast_sub hl,sub_div,div_self hn,div_eq_mul_inv]
    simp only [he,sum_sub_distrib,← mul_sum,inverse_sum hm hh,sum_const,nsmul_eq_mul,mul_one]
    rw [hs,target,Nat.cast_sub (show h ≤ m^2 from hh.le.trans (Nat.le_self_pow (by decide) _)),
      Nat.cast_sub (hh.le.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < m-k))),
      Nat.cast_mul,Nat.cast_sub hk.le,Nat.cast_pow]
    ring
  · simp only [freq_slot,Nat.cast_one,one_div,inverse_sum hm hh,target]

def sumView {s : Symbol m} (b : Fin k ↪ Allowed f s) (g : Index m k → R) :=
  (∑ e, g (view b e)) / (size f s:R)

theorem sum_view (hm : 2 ≤ m) (hh : h < m) (hk : k < m) (b : Draw f k)
    (g : Index m k → R) :
    ∑ s, sumView (b s) g = ∑ e, (target m k h e:R)*g e := by
  have he (s) : sumView (b s) g = ∑ e, if permits f s e.2 then
      (freq (slot (b s)) e.1:R) / size f s * g e else 0 := by
    let G (c : Fin m) := ∑ r, (freq (slot (b s)) r:R) * g (r,c)
    have ht : (∑ e, g (view (b s) e)) = ∑ c : Allowed f s, G c.val := by
      rw [Fintype.sum_prod_type,sum_comm,← Equiv.sum_comp (number f s) (fun c ↦ G c.val)]
      apply sum_congr rfl
      intro i _
      exact (Equiv.sum_comp (number f s) (fun j ↦ g (slot (b s) j,(number f s i).val))).trans
        (sum_freq (slot (b s)) (fun r ↦ g (r,(number f s i).val)))
    rw [sumView,ht,← sum_subtype (univ.filter (permits f s)) (by intro c; simp [permits]) G,
      sum_filter,sum_div,Fintype.sum_prod_type,sum_comm (f := fun r c ↦ if permits f s c then
        (freq (slot (b s)) r:R) / size f s * g (r,c) else 0)]
    apply sum_congr rfl
    intro c _
    by_cases hp : permits f s c <;> simp [hp,G,add_div,div_mul_eq_mul_div,sum_div]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter,← sum_mul,slot_sum hm hh hk]

def sumTable (hh : h < m) (hk : k < m) (g : Index m k → R) :=
  (∑ j, ∑ i, g (label (rowEquiv hh hk) j,label (colEquiv hh hk) i)) / (volume m h:R)

theorem volume_pos (hh : h < m) : 0 < volume m h :=
  Nat.mul_pos (Nat.zero_lt_of_lt hh)
    (Nat.sub_pos_of_lt (hh.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) _)))

theorem sum_table (hh : h < m) (hk : k < m) (g : Index m k → R) :
    sumTable hh hk g = ∑ e, (target m k h e:R)*g e := by
  have hn : (volume m h:R) ≠ 0 := Nat.cast_ne_zero.mpr (volume_pos hh).ne'
  let u := label (rowEquiv hh hk)
  let v := label (colEquiv hh hk)
  rw [sumTable,div_eq_iff hn,Fintype.sum_prod_type (fun e ↦ (target m k h e:R)*g e),
    sum_freq u (fun r ↦ ∑ i, g (r,v i)),sum_mul]
  apply sum_congr rfl
  intro r _
  rw [sum_freq v (fun c ↦ g (r,c)),mul_sum,sum_mul]
  apply sum_congr rfl
  intro c _
  have hr : freq u r = m * target m k h (r,c) := by
    unfold u
    rw [freq_label]
    cases r <;> simp [rows,deg,target]
  have hc : freq v c = m^2-h := by
    unfold v
    rw [freq_label,cols,target_col hh hk]
  rw [hr,hc,volume,Nat.cast_mul,Nat.cast_mul]
  ring

end
end
end Sudoku.Rect
