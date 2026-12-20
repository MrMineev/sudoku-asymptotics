module

public import Sudoku.RectangleHeight
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Correctness of the packed modular evaluation -/

namespace Sudoku.Rect.Circuit
@[expose] public section
open Finset
variable {q B L r : ℕ}

def exactCode (q B r : ℕ) : Circuit → ℤ
  | num n => n
  | var i => (B:ℤ) ^ (![0,1,10] i : ℕ)
  | plus a b =>
    exactCode q B r a * B^(r * (degree (slope q) b - degree (slope q) a)) +
    exactCode q B r b * B^(r * (degree (slope q) a - degree (slope q) b))
  | minus a b =>
    exactCode q B r a * B^(r * (degree (slope q) b - degree (slope q) a)) -
    exactCode q B r b * B^(r * (degree (slope q) a - degree (slope q) b))
  | times a b => exactCode q B r a * exactCode q B r b

theorem mod_cast_code (x L : ℕ) : ((x % L : ℕ) : ℤ) ≡ x [ZMOD L] := by
  simp [Int.ModEq]

theorem shift_code {x : ℕ} {z : ℤ} (hx : (x:ℤ) ≡ z [ZMOD L]) (B r i j : ℕ) :
    (shift B r i j x : ℤ) ≡ z * B^(r * (j-i)) [ZMOD L] := by
  have he : shift B r i j x = x * B^(r*(j-i)) := by
    unfold shift
    split
    · rename_i h
      simp [Nat.sub_eq_zero_of_le h]
    · rfl
  rw [he,Nat.cast_mul,Nat.cast_pow]
  exact hx.mul_right _

theorem encode_eq (hL : 0 < L) (q B r : ℕ) (a : Circuit) :
    (a.encode q B L r : ℤ) ≡ a.exactCode q B r [ZMOD L] := by
  induction a with
  | num n => rfl
  | var i => simp [encode,exactCode]
  | times a b ha hb =>
    rw [encode,exactCode]
    apply (mod_cast_code _ _).trans
    rw [Nat.cast_mul]
    exact ha.mul hb
  | plus a b ha hb =>
    rw [encode,exactCode]
    apply (mod_cast_code _ _).trans
    rw [Nat.cast_add]
    exact (shift_code ha _ _ _ _).add (shift_code hb _ _ _ _)
  | minus a b ha hb =>
    rw [encode,exactCode]
    apply (mod_cast_code _ _).trans
    rw [Nat.cast_add,Nat.cast_sub (Nat.mod_lt _ hL).le,← add_sub_assoc]
    apply Int.ModEq.sub
    · rw [Int.add_modulus_modEq_iff]
      exact shift_code ha _ _ _ _
    · exact (mod_cast_code _ _).trans (shift_code hb _ _ _ _)

def coord (q B r : ℕ) (i : Fin 3) : ℚ :=
  (B:ℚ)^(![0,1,10] i : ℕ) / (B:ℚ)^(r * slope q i)

theorem align (B r i j : ℕ) (a : ℚ) :
    (B:ℚ)^(r*i) * a * B^(r*(j-i)) = B^(r * max i j) * a := by
  rw [mul_right_comm,← pow_add,← Nat.mul_add]
  congr 3
  omega

theorem exactCode_eval (hp : 0 < B) (q r : ℕ) (a : Circuit) :
    (a.exactCode q B r : ℚ) = (B:ℚ)^(r * a.degree (slope q)) *
      a.poly.eval₂ (Int.castRingHom ℚ) (coord q B r) := by
  induction a with
  | num n =>
    rw [poly,← MvPolynomial.C_eq_natCast,MvPolynomial.eval₂_C]
    simp [exactCode,degree]
  | var i =>
    simp only [exactCode,Int.cast_pow,Int.cast_natCast,degree,poly,MvPolynomial.eval₂_X,coord]
    field_simp
  | times a b ha hb =>
    rw [exactCode,Int.cast_mul,ha,hb,poly,MvPolynomial.eval₂_mul,degree,Nat.mul_add,pow_add]
    ring
  | plus a b ha hb =>
    rw [exactCode,Int.cast_add,Int.cast_mul,Int.cast_mul,ha,hb,poly,MvPolynomial.eval₂_add,degree]
    push_cast
    rw [align,align,max_comm (b.degree _),mul_add]
  | minus a b ha hb =>
    rw [exactCode,Int.cast_sub,Int.cast_mul,Int.cast_mul,ha,hb,poly,MvPolynomial.eval₂_sub,degree]
    push_cast
    rw [align,align,max_comm (b.degree _),mul_sub]

def slot (q r d : ℕ) (e : Exponent) :=
  r * (d - (e 0 + e 1*q)) + (e 1 + 10*e 2)

theorem code_sum (hp : 0 < B) (q r : ℕ) (a : Circuit) :
    a.exactCode q B r = ∑ e ∈ a.poly.support,
      a.poly.coeff e * (B:ℤ)^slot q r (a.degree (slope q)) e := by
  apply Int.cast_injective (α := ℚ)
  rw [exactCode_eval hp,MvPolynomial.eval₂_eq',mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro e he
  have h := degree_bound (slope q) a e he
  simp [slope,Fin.sum_univ_succ] at h
  have hn : (B:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simp [Fin.prod_univ_succ,coord,slope,slot,div_pow,← pow_mul]
  generalize a.degree ![1,q,0] = d at *
  conv_lhs => lhs; rw [← Nat.sub_add_cancel h,Nat.mul_add,pow_add]
  simp only [Nat.mul_add,pow_add,show r*(e 1*q) = r*q*e 1 by ring]
  field_simp

theorem no_low_slot {p : Polynomial3} {f : Exponent → ℕ} {N : ℕ}
    (hp : 0 < B) (hb : ∀ e, (p.coeff e).natAbs < B)
    (hi : ∀ e ∈ p.support, f e < N → ∀ g ∈ p.support, f e = f g → e = g)
    (hz : (B:ℤ)^N ∣ ∑ e ∈ p.support, p.coeff e * (B:ℤ)^f e) :
    ∀ e ∈ p.support, N ≤ f e := by
  intro e he
  obtain ⟨i,hi',hmin⟩ := exists_min_image p.support f ⟨e,he⟩
  apply le_trans _ (hmin e he)
  by_contra! h
  have hu : (B:ℤ)^(f i + 1) ∣ p.coeff i * (B:ℤ)^f i := by
    rw [← add_sum_erase _ _ hi'] at hz
    refine (dvd_add_left ?_).mp ((pow_dvd_pow _ h).trans hz)
    apply dvd_sum
    intro j hj
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    have hn : f i ≠ f j := fun eq ↦ hji (hi i hi' h j hj eq).symm
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (lt_of_le_of_ne (hmin _ hj) hn)) _
  rw [pow_succ',mul_comm (p.coeff i),mul_comm (B:ℤ) ((B:ℤ)^f i)] at hu
  have hd := (mul_dvd_mul_iff_left (pow_ne_zero (f i) (Nat.cast_ne_zero.mpr hp.ne'))).mp hu
  exact MvPolynomial.mem_support_iff.mp hi'
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hb i))

theorem degree_check {a : Circuit} {d l : ℕ} (hp : 0 < B) (hr : 0 < r)
    (hb : a.height < B) (hd : a.degree (slope q) = d)
    (he : a.encode q B (B^(r*(d-l))) r = 0)
    (hw : ∀ e ∈ a.poly.support, l < e 0 + e 1*q → e 1 + 10*e 2 < r)
    (hj : ∀ e ∈ a.poly.support, e 1 < 10) :
    ∀ e ∈ a.poly.support, e 0 + e 1*q ≤ l := by
  have hm (e : Exponent) (h : e ∈ a.poly.support) : e 0 + e 1*q ≤ d := by
    simpa [slope,Fin.sum_univ_succ,show degree ![1,q,0] a = d from hd] using
      degree_bound (slope q) a e h
  have hu (e : Exponent) (h : e ∈ a.poly.support) :
      slot q r d e < r * (d-l) ↔ l < e 0 + e 1*q := by
    rw [slot]
    constructor
    · intro hlt
      by_contra! hle
      have := Nat.mul_le_mul_left r (Nat.sub_le_sub_left hle d)
      omega
    · intro hlt
      have hv := hm e h
      have := Nat.mul_le_mul_left r (show d - (e 0 + e 1*q) + 1 ≤ d-l by omega)
      rw [Nat.mul_add,mul_one] at this
      have := hw e h hlt
      omega
  have hz := encode_eq (pow_pos hp (r*(d-l))) q B r a
  rw [he,Nat.cast_zero,Nat.cast_pow,code_sum hp,hd] at hz
  suffices ∀ e ∈ a.poly.support, r*(d-l) ≤ slot q r d e from
    fun e h ↦ le_of_not_gt fun hc ↦ (this e h).not_gt ((hu e h).mpr hc)
  apply no_low_slot hp (fun e ↦ (coeff_le a e).trans_lt hb) _
    (Int.modEq_zero_iff_dvd.mp hz.symm)
  intro e h hlt g hg heg
  have h₁ := hw e h ((hu e h).mp hlt)
  have h₂ := hw g hg ((hu g hg).mp (heg ▸ hlt))
  have hs := congrArg (· % r) heg
  simp only [slot,Nat.mul_add_mod,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at hs
  rw [slot,slot,hs] at heg
  have ht := Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel heg)
  have h₃ := hj e h
  have h₄ := hj g hg
  have heq : e 1 = g 1 := by omega
  have h₅ := hm e h
  have h₆ := hm g hg
  rw [heq] at ht h₅
  ext i
  fin_cases i <;> simp <;> omega

end
end Sudoku.Rect.Circuit
