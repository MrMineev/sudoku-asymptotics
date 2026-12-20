module

public import Sudoku.LetterContraction

/-! # Splitting a coordinate of a finite product -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset Real Function
open scoped Classical
noncomputable section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {S : Finset α} {s : α} {m : ℕ}

def cube (d : β) (S : Finset α) := univ.filter fun v : α → β ↦ ∀ t ∉ S, v t = d

theorem cube_empty (d : β) : cube (α := α) d ∅ = {fun _ ↦ d} := by
  ext
  simp [cube,funext_iff]

theorem cube_univ (d : β) : cube d (univ : Finset α) = univ := by
  ext; simp [cube]

theorem cube_sum (hs : s ∉ S) (d : β) (F : (α → β) → ℝ) :
    ∑ v ∈ cube d (insert s S), F v = ∑ v ∈ cube d S, ∑ y, F (update v s y) := by
  rw [← sum_product' (cube d S) univ (fun v y ↦ F (update v s y))]
  symm
  refine sum_bij' (fun p _ ↦ update p.1 s p.2) (fun v _ ↦ (update v s d,v s))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro t ht
    simp only [mem_insert,not_or] at ht
    rw [update_of_ne ht.1]
    exact (mem_filter.mp (mem_product.mp hp).1).2 _ ht.2
  · intro v hv
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    intro t ht
    by_cases h : t = s
    · simp [h]
    simp only [update_of_ne h]
    exact (mem_filter.mp hv).2 t (by simp [h,ht])
  · intro p hp
    have he := (mem_filter.mp (mem_product.mp hp).1).2 s hs
    simp [update_idem,← he]
  · intro v _
    simp [update_idem]

abbrev Row (α : Type) (m : ℕ) := (α → Fin m) → ℝ

def reduce (s : α) (R : Row α m) : Row α m :=
  fun w ↦ size (fun y ↦ R (update w s y))

def rowSize (d : Fin m) (S : Finset α) (R : Row α m) :=
  √(∑ w ∈ cube d S, (R w)^2)

theorem reduce_size (hs : s ∉ S) (d : Fin m) (R : Row α m) :
    rowSize d S (reduce s R) = rowSize d (insert s S) R := by
  unfold rowSize
  rw [cube_sum hs]
  simp only [reduce,size,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]

abbrev Rows (α : Type) (m : ℕ) := Fin m → Row α m

def Supported (d : Fin m) (I : α → Finset (Fin m)) (S : Finset α) (R : Rows α m) :=
  ∀ t ∈ S, ∀ i ∉ I t, ∀ w, w t ≠ d → R i w = 0

omit [Fintype α] in
theorem reduce_support {I : α → Finset (Fin m)} {R : Rows α m} {d : Fin m}
    (hs : s ∉ S) (h : Supported d I (insert s S) R) :
    Supported d I S (fun i ↦ reduce s (R i)) := by
  intro t ht i hi w hw
  have hn : t ≠ s := fun e ↦ hs (e ▸ ht)
  have hz (y : Fin m) : R i (update w s y) = 0 :=
    h t (mem_insert_of_mem ht) i hi _ (by simpa [hn] using hw)
  simp [reduce,size,hz]

theorem rate_size (d : Fin m) (I : Finset (Fin m)) (R : Table m) (i : Fin m)
    (hr : ∀ y, 0 ≤ R i y) (hp : i ∉ I → ∀ y, y ≠ d → R i y = 0) :
    rate I R i = size (R i) := by
  unfold rate
  split
  · rfl
  rename_i h
  unfold size
  rw [sum_eq_single d (fun y _ hy ↦ hp h y hy) (by simp),
    sum_eq_single d (fun y _ hy ↦ by simp [hp h y hy]) (by simp),Real.sqrt_sq (hr _)]

end
end
end Sudoku.Network.Letters
