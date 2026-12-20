module

public import Sudoku.GraphEnergy
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing graphs with a contraction on the band side only

For each band count `a`, pay `exp b` for choosing the active bands
and sum directly over all subsets of the `m` stacks by the binomial
theorem. This keeps the stack leaves and avoids a cutoff in `b/a`.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {R D c : ℝ} {w v : ℕ → ℝ}

def Restricted (v : ℕ → ℝ) (m : ℕ) (D : ℝ) :=
  ∀ a ≤ m, energy v a ≤ ((a:ℝ)/m * D)^2

theorem restricted_band (hm : 0 < m) (hw : ∀ d < 2, w d = 0)
    (hr : energy w m ≤ R^2) : Restricted w m R := by
  intro a ha
  rw [mul_pow]
  exact (energy_le hw hm ha).trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _))

theorem restricted_stack (hm : 0 < m) (h0 : v 0 = 0)
    (h1 : v 1 ^ 2 ≤ (D / m)^2) (hd : energy v m ≤ D^2) : Restricted v m (2*D) := by
  let u (d : ℕ) := if d < 2 then 0 else v d
  have hu : energy u m ≤ D^2 := by
    refine le_trans ?_ hd
    apply sum_le_sum
    intro d _
    unfold u
    split
    · simp; positivity
    · exact le_rfl
  have he := restricted_band hm (w := u) (fun _ h ↦ ite_eq_left h) hu
  intro a ha
  have hs : energy v a = energy u a + a * v 1 ^ 2 := by
    cases a with
    | zero => simp [energy,u,h0]
    | succ n =>
      simp only [energy,sum_range_succ',Nat.choose_zero_right]
      have h (i : ℕ) : u (i+1+1) = v (i+1+1) := ite_eq_right (by omega)
      simp [h,h0,show u 0 = 0 from rfl,show u 1 = 0 from rfl]
  rw [hs]
  apply (add_le_add (he a ha) (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg a))).trans
  have h : (a:ℝ) ≤ a^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) a
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sq_nonneg (D / m)))).trans
  rw [← mul_pow,show (a:ℝ)*(D/m) = a/m*D by ring,
    show (a:ℝ)/m*(2*D) = 2*(a/m*D) by ring]
  nlinarith [sq_nonneg ((a:ℝ)/m * D)]

variable {S : Finset (Finset (Cell m))} {f : Finset (Cell m) → ℝ}

def OneSided (S : Finset (Finset (Cell m))) (f : Finset (Cell m) → ℝ)
    (w v : ℕ → ℝ) (c : ℝ) :=
  ∀ E ∈ S, |f E| ≤ c^(E.image Prod.fst).card * (leftProduct w E * rightProduct v E)

def OnSupport (S : Finset (Finset (Cell m))) (f : Finset (Cell m) → ℝ)
    (v : ℕ → ℝ) (D : ℝ) :=
  ∀ E ∈ S, f E ≠ 0 → energy v (E.image Prod.fst).card ≤
    (((E.image Prod.fst).card:ℝ)/m * D)^2

def OnStacks (S : Finset (Finset (Cell m))) (f : Finset (Cell m) → ℝ)
    (w : ℕ → ℝ) (R : ℝ) :=
  ∀ E ∈ S, f E ≠ 0 → energy w (E.image Prod.snd).card ≤
    (((E.image Prod.snd).card:ℝ)/m * R)^2

theorem fixed_support (hc : 0 ≤ c) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hw : OnStacks S f w R) (hv : OnSupport S f v D) (hf : OneSided S f w v c)
    {A B : Finset (Fin m)} (hs : ∀ E ∈ S, active E = (A,B)) :
    ∑ E ∈ S, |f E| ≤ (c*R)^A.card * ((B.card:ℝ)/m)^A.card *
      ((A.card:ℝ)/m * D)^B.card := by
  have he (E) (h : E ∈ S) : E.image Prod.fst = A ∧ E.image Prod.snd = B :=
    Prod.mk.inj (hs E h)
  by_cases hn : ∃ E ∈ S, f E ≠ 0
  case neg =>
    push Not at hn
    rw [sum_eq_zero (fun E h ↦ by rw [hn E h,abs_zero])]
    positivity
  obtain ⟨E,hE,hne⟩ := hn
  have ha := hv E hE hne
  have hb := hw E hE hne
  rw [(he E hE).1] at ha
  rw [(he E hE).2] at hb
  have bound {v : ℕ → ℝ} {r : ℝ} {U V : Finset (Fin m)}
      (h : energy v V.card ≤ ((V.card:ℝ)/m * r)^2) {p q : Endpoint m}
      (hi : Function.Injective (fun e ↦ (p e,q e)))
      (hs : ∀ E ∈ S, E.image p = U ∧ E.image q = V) :
      ∑ E ∈ S, vertexProduct v p q E ^ 2 ≤ (((V.card:ℝ)/m * r)^U.card)^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact (sum_vertex_sq v hi hs).trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ ↦ by positivity) h _)
  have hl := bound hb (fun _ _ h ↦ h) he
  have ht := bound ha (fun _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun E h ↦ (he E h).symm)
  calc
    _ ≤ c^A.card * ∑ E ∈ S, leftProduct w E * rightProduct v E := by
      rw [mul_sum]
      exact sum_le_sum fun E h ↦ by simpa only [(he E h).1] using hf E h
    _ ≤ c^A.card * ((((B.card:ℝ)/m * R)^A.card) * (((A.card:ℝ)/m * D)^B.card)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact (sum_mul_sq_le_sq_mul_sq S _ _).trans
        (mul_le_mul hl ht (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
    _ = _ := by simp only [mul_pow]; ring

theorem band_cost (hm : 0 < m) (a b : ℕ) :
    (m.choose a : ℝ) * ((b:ℝ)/m)^a ≤ exp b := by
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div a m)
    (by positivity : 0 ≤ ((b:ℝ)/m)^a))
  rw [div_pow]
  apply le_trans _ (pow_div_factorial_le_exp b (by positivity) a)
  exact le_of_eq (by field_simp)

theorem stack_cost (hm : 0 < m) (hd : 0 ≤ D) (a : ℕ) :
    ∑ B ∈ (univ : Finset (Fin m)).powerset,
      exp B.card * ((a:ℝ)/m * D)^B.card ≤ exp (exp 1 * D)^a := by
  let x := exp 1 * ((a:ℝ)/m * D)
  calc
    _ = (x+1)^m := by
      simpa [x,mul_pow,← exp_nat_mul] using
        sum_pow_mul_eq_add_pow x 1 (univ : Finset (Fin m))
    _ ≤ (exp x)^m := pow_le_pow_left₀ (by unfold x; positivity) (add_one_le_exp _) _
    _ = _ := by rw [← exp_nat_mul,← exp_nat_mul]; unfold x; congr 1; field_simp

theorem fixed_bands (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hw : OnStacks S f w R) (hv : OnSupport S f v D) (hf : OneSided S f w v c)
    (a : ℕ) (hs : ∀ E ∈ S, (E.image Prod.fst).card = a) :
    ∑ E ∈ S, |f E| ≤ (c*R*exp (exp 1 * D))^a := by
  let U := (univ : Finset (Fin m))
  let T := powersetCard a U ×ˢ U.powerset
  have ht (E) (h : E ∈ S) : active E ∈ T :=
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs E h⟩,
      mem_powerset.mpr (subset_univ _)⟩
  rw [← sum_fiberwise_of_maps_to ht,sum_product_right,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (stack_cost hm hd a) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro B _
  apply le_trans (sum_le_card_nsmul _ _
    ((c*R)^a * ((B.card:ℝ)/m)^a * ((a:ℝ)/m * D)^B.card) ?_)
  · simp only [U,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (band_cost hm a B.card) (by positivity :
        0 ≤ ((a:ℝ)/m * D)^B.card)) (by positivity : 0 ≤ (c*R)^a))
    exact le_of_eq (by ring)
  · intro A h
    have hg : OneSided (S.filter fun E ↦ active E = (A,B)) f w v c :=
      fun E h ↦ hf E (mem_filter.mp h).1
    simpa only [(mem_powersetCard.mp h).2] using
      fixed_support hc hr hd (fun E h ↦ hw E (mem_filter.mp h).1)
        (fun E h ↦ hv E (mem_filter.mp h).1) hg
        (A := A) (B := B) (fun E h ↦ (mem_filter.mp h).2)

theorem supported_sum (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hw : OnStacks S f w R) (hv : OnSupport S f v D) (hf : OneSided S f w v c)
    (r : ℕ) (hs : ∀ E ∈ S, r ≤ (E.image Prod.fst).card)
    (hx : c*R*exp (exp 1 * D) ≤ 1/2) :
    ∑ E ∈ S, |f E| ≤ 2 * (c*R*exp (exp 1 * D))^r := by
  let x := c*R*exp (exp 1 * D)
  have hn : 0 ≤ x := by unfold x; positivity
  let bands (E : Finset (Cell m)) := (E.image Prod.fst).card
  have ht (E) (h : E ∈ S) : bands E ∈ Ico r (m+1) :=
    mem_Ico.mpr ⟨hs E h,Nat.lt_succ_of_le
      (by simpa [bands] using card_le_univ (E.image Prod.fst))⟩
  rw [← sum_fiberwise_of_maps_to ht]
  calc
    _ ≤ ∑ a ∈ Ico r (m+1), x^a := by
      apply sum_le_sum
      intro a _
      exact fixed_bands hm hc hr hd (fun E h ↦ hw E (mem_filter.mp h).1)
        (fun E h ↦ hv E (mem_filter.mp h).1)
        (fun E h ↦ hf E (mem_filter.mp h).1)
        a (fun E h ↦ (mem_filter.mp h).2)
    _ ≤ 2 * x^r := by
      rw [sum_Ico_eq_sum_range]
      simp_rw [pow_add,← mul_sum]
      rw [mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hn _)
      have h : 0 ≤ ∑ i ∈ range (m+1-r), x^i := sum_nonneg fun _ _ ↦ pow_nonneg hn _
      change x ≤ 1/2 at hx
      nlinarith [mul_neg_geom_sum x (m+1-r),pow_nonneg hn (m+1-r)]

theorem asymmetric_sum (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hw : Restricted w m R) (hv : OnSupport S f v D) (hf : OneSided S f w v c)
    (hs : ∀ E ∈ S, E.Nonempty) (hx : c*R*exp (exp 1 * D) ≤ 1/2) :
    ∑ E ∈ S, |f E| ≤ 2 * (c*R*exp (exp 1 * D)) := by
  simpa only [pow_one] using supported_sum hm hc hr hd
    (fun E _ _ ↦ hw _ (by simpa using card_le_univ (E.image Prod.snd))) hv hf 1
    (fun E h ↦ card_pos.mpr ((hs E h).image _)) hx

end
end
end Sudoku.Rect
