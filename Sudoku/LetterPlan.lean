module

public import Sudoku.LetterExpansion
public import Sudoku.Envelope

/-! # Charging a requested letter on its first deletion

A link is a pending request. The links form a partial matching between
letters and marked columns. Deleting a line pair removes the column's
price and can hit at most one further link.
-/

namespace Sudoku.Network
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem prod_skip (i : Fin (n+1)) (f : Fin (n+1) → ℝ) :
    ∏ k, f k = f i * ∏ r, f (skip i r) := by
  rw [← Equiv.prod_comp (Equiv.swap 0 i) f,Fin.prod_univ_succ,Equiv.swap_apply_left]
  rfl

structure Plan (n : ℕ) where
  marks : Finset (Fin n)
  link : Fin n → Fin n → Prop
  gain : Fin n → ℝ
  marked : ∀ {i j}, link i j → j ∈ marks
  row : ∀ {i j k}, link i j → link i k → j = k
  col : ∀ {i r j}, link i j → link r j → i = r

namespace Plan

def drop (P : Plan (n+1)) (i j : Fin (n+1)) : Plan n where
  marks := remaining P.marks j
  link r l := P.link (skip i r) (skip j l)
  gain l := P.gain (skip j l)
  marked h := mem_filter.mpr ⟨mem_univ _,P.marked h⟩
  row a b := skip_inj _ (P.row a b)
  col a b := skip_inj _ (P.col a b)

@[simp] theorem mem_drop (P : Plan (n+1)) (i j : Fin (n+1)) (l : Fin n) :
    l ∈ (P.drop i j).marks ↔ skip j l ∈ P.marks := by simp [drop,remaining]

theorem drop_card (P : Plan (n+1)) (i j : Fin (n+1)) :
    (P.drop i j).marks.card ≤ P.marks.card := by
  exact card_le_card_of_injOn (skip j) (fun l hl ↦ (P.mem_drop i j l).mp hl)
    (skip_inj j).injOn

variable (P : Plan n)

def weight (i j : Fin n) := if P.link i j then P.gain j else 1
def price (C : ℝ) (j : Fin n) := (if j ∈ P.marks then C else 1) * ∏ i, P.weight i j
def cost (C : ℝ) := ∏ j, P.price C j
def Hit (i j : Fin n) := ∃ k, k ≠ j ∧ P.link i k
def hits (j : Fin n) := univ.filter fun i ↦ P.Hit i j
def fee (h : ℝ) (i j : Fin n) := if P.Hit i j then 1/h else 1
def rate (h : ℝ) (j : Fin n) := if j ∈ P.marks then h else 1

variable {P} {i j : Fin n} {C h : ℝ}

theorem hit_count (P : Plan n) (j : Fin n) : (P.hits j).card ≤ P.marks.card := by
  have he (r) (hr : r ∈ P.hits j) : ∃ k, P.link r k := by
    obtain ⟨k,_,hk⟩ := (mem_filter.mp hr).2
    exact ⟨k,hk⟩
  choose! f hf using he
  exact card_le_card_of_injOn f (fun r hr ↦ P.marked (hf r hr))
    (fun r hr s hs e ↦ P.col (hf r hr) (e.symm ▸ hf s hs))

theorem price_link (C : ℝ) (e : P.link i j) : P.price C j = C * P.gain j := by
  rw [price,ite_eq_left (P.marked e),prod_eq_single i]
  · simp [weight,e]
  · exact fun r _ hr ↦ ite_eq_right (fun a ↦ hr (P.col a e))
  · simp

theorem price_free (C : ℝ) (e : ∀ i, ¬ P.link i j) :
    P.price C j = if j ∈ P.marks then C else 1 := by simp [price,weight,e]

theorem fee_pos (P : Plan n) (hh : 0 < h) (i j : Fin n) : 0 < P.fee h i j := by
  unfold fee; split <;> positivity

theorem rate_pos (P : Plan n) (hh : 0 < h) (j : Fin n) : 0 < P.rate h j := by
  unfold rate; split <;> positivity

theorem cost_pos (P : Plan n) (hc : 0 < C) (hg : ∀ j, 0 < P.gain j) :
    0 < P.cost C := by
  apply prod_pos
  intro j _
  by_cases he : ∃ i, P.link i j
  · obtain ⟨i,hi⟩ := he
    rw [price_link C hi]
    exact mul_pos hc (hg j)
  rw [price_free C (not_exists.mp he)]
  split <;> positivity

theorem rate_le_price (P : Plan n) (hc : 1 ≤ C) (hh : 0 < h) (hh' : h ≤ 1)
    (hg : ∀ j, h ≤ P.gain j) (j : Fin n) : P.rate h j ≤ P.price C j := by
  by_cases he : ∃ i, P.link i j
  · obtain ⟨i,hi⟩ := he
    rw [price_link C hi,rate,ite_eq_left (P.marked hi)]
    exact (hg j).trans (le_mul_of_one_le_left (hh.le.trans (hg j)) hc)
  rw [price_free C (not_exists.mp he),rate]
  split <;> linarith

theorem drop_identity (P : Plan (n+1)) (C : ℝ) (i j : Fin (n+1)) :
    P.cost C = P.price C j * (∏ l, P.weight i (skip j l)) * (P.drop i j).cost C := by
  rw [cost,prod_skip j,mul_assoc,cost,← prod_mul_distrib]
  refine congrArg (P.price C j * ·) (prod_congr rfl fun l _ ↦ ?_)
  simp only [price,mem_drop]
  rw [prod_skip i,mul_left_comm]
  rfl

theorem drop_free (P : Plan (n+1)) (C : ℝ) {i j : Fin (n+1)} (he : ¬ P.Hit i j) :
    P.cost C = P.price C j * (P.drop i j).cost C := by
  have h (l) : ¬ P.link i (skip j l) := fun e ↦ he ⟨_,skip_ne j l,e⟩
  rw [drop_identity P C i j]
  simp [weight,h]

theorem drop_bound (P : Plan (n+1)) (hc : 1 ≤ C) (hh : 0 < h) (hh' : h ≤ 1)
    (hg : ∀ j, h ≤ P.gain j) (i j : Fin (n+1)) :
    (P.drop i j).cost C ≤ P.cost C * (P.fee h i j / P.rate h j) := by
  have hd := (P.drop i j).cost_pos (by linarith : 0 < C)
    (fun l ↦ hh.trans_le (hg (skip j l)))
  rw [← mul_div_assoc,le_div_iff₀ (P.rate_pos hh j),mul_comm]
  apply (mul_le_mul_of_nonneg_right (P.rate_le_price hc hh hh' hg j) hd.le).trans
  by_cases he : P.Hit i j
  · have ht : h ≤ ∏ l, P.weight i (skip j l) := by
      by_cases hu : ∃ l, P.link i (skip j l)
      · obtain ⟨l,hl⟩ := hu
        rw [prod_eq_single l]
        · simpa [weight,hl] using hg (skip j l)
        · exact fun k _ hk ↦ ite_eq_right (fun e ↦ hk (skip_inj j (P.row e hl)))
        · simp
      simpa [weight,not_exists.mp hu] using hh'
    have hp := (P.rate_pos hh j).trans_le (P.rate_le_price hc hh hh' hg j)
    rw [fee,ite_eq_left he,← div_eq_mul_one_div,le_div_iff₀ hh,drop_identity P C i j,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hp.le) hd.le
  rw [fee,ite_eq_right he,mul_one,drop_free P C he]

end Plan
end
end
end Sudoku.Network
