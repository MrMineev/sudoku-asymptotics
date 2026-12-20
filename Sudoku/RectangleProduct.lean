module

public import Sudoku.RectangleFourier
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Option

/-! # The partial-stack polynomial as a product of independent one-symbol factors -/

namespace Sudoku.Rect
@[expose] public section
open Finset Function
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h}

def permits (f : Placement m h) (s : Symbol m) (c : Fin m) :=
  ∀ p, f p = s → c ≠ p.2

theorem available (f : Placement m h) (c : Fin m) :
    (∑ s, if permits f s c then 1 else 0 : ℕ) = m^2-h := by
  let g (i : Fin h) := f (i,c)
  have hg : Injective g := fun _ _ he ↦ congrArg Prod.fst (f.injective he)
  have he (s : Symbol m) : permits f s c ↔ s ∉ univ.image g := by
    constructor
    · intro hp he
      obtain ⟨i,_,hi⟩ := mem_image.mp he
      exact hp (i,c) hi rfl
    · rintro hn ⟨i,d⟩ hi rfl
      exact hn (mem_image.mpr ⟨i, mem_univ _,hi⟩)
  rw [sum_boole,show univ.filter (fun s ↦ permits f s c) = (univ.image g)ᶜ from by
    ext; simp [he],card_compl,card_image_of_injective _ hg]
  simp [Symbol]

def entry {s : Symbol m} (a : Fin k ↪ Allowed f s) (e : Index m k) : ℕ :=
  match e.1 with
  | some i => if (a i).val = e.2 then 1 else 0
  | none => (if permits f s e.2 then 1 else 0) -
      ∑ i, if (a i).val = e.2 then 1 else 0

theorem entry_total {s : Symbol m} (a : Fin k ↪ Allowed f s) (c : Fin m) :
    entry a (none,c) + ∑ i : Fin k, entry a (some i,c) =
      if permits f s c then 1 else 0 := by
  simp only [entry]
  apply Nat.sub_add_cancel
  rw [sum_boole]
  split
  · apply card_le_one.mpr
    intro i hi j hj
    exact a.injective (Subtype.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  · rename_i hn
    apply le_of_eq
    rw [Nat.cast_id, card_eq_zero, eq_empty_iff_forall_notMem]
    intro i hi
    apply hn
    rw [← (mem_filter.mp hi).2]
    exact (a i).property

theorem profile_sum (a : Draw f k) (e : Index m k) :
    profile a e = ∑ s, entry (a s) e := by
  have he i c : used a i c = ∑ s, entry (a s) (some i,c) := by
    simp [used, Fibre, entry, Fintype.card_subtype]
  rcases e with ⟨_|i,c⟩
  · have ht := sum_congr (s₁ := univ) rfl (fun s _ ↦ entry_total (a s) c)
    rw [sum_add_distrib, sum_comm (f := fun s i ↦ entry (a s) (some i,c)), available] at ht
    simp only [profile, he]
    omega
  · exact he i c

theorem row_sum (a : Draw f k) (i : Fin k) :
    ∑ c, profile a (some i,c) = m^2 := by
  simp only [profile_sum,entry]
  rw [sum_comm]
  simp [Symbol]

theorem col_sum (a : Draw f k) (c : Fin m) :
    ∑ r : Option (Fin k), profile a (r,c) = m^2-h := by
  simp_rw [profile_sum]
  rw [sum_comm, ← available f c]
  exact sum_congr rfl fun s _ ↦ by rw [Fintype.sum_option]; exact entry_total (a s) c

def factor (f : Placement m h) (s : Symbol m) (z : Array m k) : ℂ :=
  (∑ a : Fin k ↪ Allowed f s, monomial z (entry a)) /
    Fintype.card (Fin k ↪ Allowed f s)

theorem generating_product (f : Placement m h) (z : Array m k) :
    generating f z = ∏ s, factor f s z := by
  have he (a : Draw f k) : monomial z (profile a) = ∏ s, monomial z (entry (a s)) := by
    simp only [monomial,profile_sum]
    rw [prod_comm (s := (univ : Finset (Symbol m)))]
    simp only [prod_pow_eq_pow_sum]
  simp only [generating, factor, prod_div_distrib, Draw, Fintype.card_pi, Nat.cast_prod,
    Fintype.prod_sum, he]

end
end
end Sudoku.Rect
