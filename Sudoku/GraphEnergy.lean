module

public import Sudoku.VertexEnergy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Summing a contraction estimate over bipartite graphs

For fixed support, Cauchy–Schwarz separates the band and stack weights.
The two restricted energies cancel the cost of choosing this support.
-/

namespace Sudoku
@[expose] public section
open Finset Filter Real
open scoped Classical
noncomputable section
variable {m a b : ℕ} {w : ℕ → ℝ} {c R : ℝ}

def active (E : Finset (Cell m)) := (E.image Prod.fst,E.image Prod.snd)

def leftProduct (w : ℕ → ℝ) (E : Finset (Cell m)) :=
  vertexProduct w Prod.fst Prod.snd E

def rightProduct (w : ℕ → ℝ) (E : Finset (Cell m)) :=
  vertexProduct w Prod.snd Prod.fst E

/-- A saving of `c` per active vertex relative to the product of tensor norms. -/
def DiagramControl (m : ℕ) (w : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ E ∈ graphs m, |diagram E| ≤ c ^ ((sizes E).1 + (sizes E).2) *
    (leftProduct w E * rightProduct w E)

private theorem restricted_sq (hm : 0 < m) (hw : ∀ d < 2, w d = 0)
    (hR : energy w m ≤ R^2) {v u : Endpoint m}
    (hi : Function.Injective (fun e ↦ (v e,u e)))
    {A B : Finset (Fin m)} {S : Finset (Finset (Cell m))}
    (hs : ∀ E ∈ S, E.image v = A ∧ E.image u = B) :
    ∑ E ∈ S, vertexProduct w v u E ^ 2 ≤ (((B.card:ℝ)/m * R)^A.card)^2 := by
  have hb : B.card ≤ m := by simpa using card_le_univ B
  apply (sum_vertex_sq w hi hs).trans
  rw [← pow_mul,Nat.mul_comm,pow_mul,mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity)
    ((energy_le hw hm hb).trans (mul_le_mul_of_nonneg_left hR (sq_nonneg _))) _

theorem fixed_active_le (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 ≤ R)
    (hw : ∀ d < 2, w d = 0) (hR : energy w m ≤ R^2) (hd : DiagramControl m w c)
    {A B : Finset (Fin m)} {S : Finset (Finset (Cell m))}
    (hs : ∀ E ∈ S, E ∈ graphs m ∧ active E = (A,B)) :
    ∑ E ∈ S, |diagram E| ≤ (c*R)^(A.card+B.card) *
      (((B.card:ℝ)/m)^A.card * ((A.card:ℝ)/m)^B.card) := by
  have he (E) (h : E ∈ S) : E.image Prod.fst = A ∧ E.image Prod.snd = B :=
    Prod.mk.inj (hs E h).2
  have hl : ∑ E ∈ S, leftProduct w E ^ 2 ≤ (((B.card:ℝ)/m * R)^A.card)^2 :=
    restricted_sq hm hw hR (fun _ _ h ↦ h) he
  have ht : ∑ E ∈ S, rightProduct w E ^ 2 ≤ (((A.card:ℝ)/m * R)^B.card)^2 :=
    restricted_sq hm hw hR (fun _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun E h ↦ (he E h).symm)
  calc
    _ ≤ c^(A.card+B.card) * ∑ E ∈ S, leftProduct w E * rightProduct w E := by
      rw [mul_sum]
      apply sum_le_sum
      intro E h
      simpa only [sizes,(he E h).1,(he E h).2] using hd E (hs E h).1
    _ ≤ c^(A.card+B.card) * ((((B.card:ℝ)/m * R)^A.card) *
        (((A.card:ℝ)/m * R)^B.card)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact (sum_mul_sq_le_sq_mul_sq S _ _).trans
        (mul_le_mul hl ht (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
    _ = _ := by simp only [mul_pow,pow_add]; ring

private theorem support_cost (hm : 0 < m) (a b : ℕ) :
    (m.choose a : ℝ) * ((b:ℝ)/m)^a ≤ exp b := by
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div a m)
    (by positivity : 0 ≤ ((b:ℝ)/m)^a))
  rw [div_pow]
  apply le_trans _ (pow_div_factorial_le_exp b (by positivity) a)
  exact le_of_eq (by field_simp)

theorem mass_le_energy (hm : 0 < m) (hc : 0 ≤ c) (hr : 0 ≤ R)
    (hw : ∀ d < 2, w d = 0) (hR : energy w m ≤ R^2) (hd : DiagramControl m w c)
    (a b : ℕ) : mass m a b ≤ (exp 1 * (c*R))^(a+b) := by
  let S := (graphs m).filter fun E ↦ sizes E = (a,b)
  let U := (univ : Finset (Fin m))
  let T := powersetCard a U ×ˢ powersetCard b U
  have hT (E) (h : E ∈ S) : active E ∈ T := by
    obtain ⟨ha,hb⟩ := Prod.mk.inj (mem_filter.mp h).2
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ha⟩,
      mem_powersetCard.mpr ⟨subset_univ _,hb⟩⟩
  change ∑ E ∈ S, |diagram E| ≤ _
  rw [← sum_fiberwise_of_maps_to hT]
  apply le_trans (sum_le_card_nsmul _ _
    ((c*R)^(a+b) * (((b:ℝ)/m)^a * ((a:ℝ)/m)^b)) ?_)
  · simp only [T,U,card_product,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_mul]
    calc
      _ = ((m.choose a : ℝ) * ((b:ℝ)/m)^a * ((m.choose b : ℝ) * ((a:ℝ)/m)^b)) *
          (c*R)^(a+b) := by ring
      _ ≤ exp b * exp a * (c*R)^(a+b) := by
        gcongr
        · exact support_cost hm a b
        · exact support_cost hm b a
      _ = _ := by
        rw [← exp_add,mul_pow (exp 1),← exp_nat_mul,mul_one,Nat.cast_add,add_comm (b:ℝ)]
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have hs (E) (he : E ∈ S.filter fun E ↦ active E = (A,B)) :
        E ∈ graphs m ∧ active E = (A,B) :=
      ⟨(mem_filter.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
    simpa only [(mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2] using
      fixed_active_le hm hc hr hw hR hd hs

theorem graphs_of_energy {C : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ R)
    (h : ∀ᶠ m : ℕ in atTop, ∃ w : ℕ → ℝ, (∀ d < 2, w d = 0) ∧
      energy w m ≤ R^2 ∧ DiagramControl m w (C/m)) : GraphEstimate := by
  refine ⟨exp 1 * (C*R),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h] with m hm h
  obtain ⟨w,hw,hR,hd⟩ := h
  intro a _ b _
  rw [show exp 1 * (C*R) / m = exp 1 * (C/m*R) by ring]
  exact mass_le_energy hm (by positivity) hr hw hR hd a b

end
end
end Sudoku
