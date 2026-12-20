module

public import Sudoku.RelativeLetters

/-! # Peeling a single letter or a pair of equal letters

After removing a pair we assign weight one to its value. This prevents
the last copy in a larger block from earning a spurious singleton gain.
-/

namespace Sudoku.Network
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {I : Finset (Fin m)} {i j : Fin m} {f : Fin m → ℝ}
  {v : Fin m → Fin m}

theorem solo_nonneg (hf : ∀ y, 0 ≤ f y) (I : Finset (Fin m)) (v : Fin m → Fin m) :
    0 ≤ soloProduct f I v := prod_nonneg fun _ _ ↦ hf _

theorem solo_insert (hi : i ∉ I) (hu : ∀ j ∈ I, v j ≠ v i) (f : Fin m → ℝ) :
    soloProduct f (insert i I) v = f (v i) * soloProduct f I v := by
  have he : solos (insert i I) v = insert i (solos I v) := by
    ext j
    by_cases h : j = i
    · subst j
      simp [solos]
      exact fun k hk e ↦ (hu k hk e).elim
    by_cases hj : j ∈ I
    · simp [solos,h,hj,(hu j hj).symm]
    · simp [solos,h,hj]
  rw [soloProduct,he,prod_insert (by simp [solos,hi])]
  rfl

theorem solo_pair (hi : i ∉ I) (hj : j ∈ I) (he : v j = v i) (f : Fin m → ℝ) :
    soloProduct f (insert i I) v =
      soloProduct (freeWeight f {v i}) (I.erase j) v := by
  have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
  have hset : solos (insert i I) v = (solos (I.erase j) v).filter (fun k ↦ v k ≠ v i) := by
    ext k
    simp only [solos,mem_filter,mem_insert,mem_erase]
    constructor
    · rintro ⟨hk,hu⟩
      have hn : v k ≠ v i := fun h ↦ hij ((hu i (.inl rfl) h.symm).trans
        (hu j (.inr hj) (he.trans h.symm)).symm)
      exact ⟨⟨⟨fun h ↦ hn (h.symm ▸ he),hk.resolve_left (fun h ↦ hn (congrArg v h))⟩,
        fun l hl ↦ hu l (.inr hl.2)⟩,hn⟩
    · rintro ⟨⟨⟨_,hk⟩,hu⟩,hn⟩
      refine ⟨.inr hk,?_⟩
      rintro l (rfl | hl) h
      · exact (hn h.symm).elim
      · exact hu l ⟨fun e ↦ hn (h.symm.trans ((congrArg v e).trans he)),hl⟩ h
  rw [soloProduct,hset,prod_filter,soloProduct]
  apply prod_congr rfl
  intro k _
  simp [freeWeight,ite_not]

def pin (y x : Fin m) : ℝ := if x = y then 1 else 0

theorem pin_nonneg (y x : Fin m) : 0 ≤ pin y x := by unfold pin; split <;> simp

theorem free_nonneg (hf : ∀ y, 0 ≤ f y) (P : Finset (Fin m)) (x : Fin m) :
    0 ≤ freeWeight f P x := by unfold freeWeight; split <;> simp [hf]

theorem solo_split (hi : i ∉ I) (hf : ∀ y, 0 ≤ f y) (v : Fin m → Fin m) :
    soloProduct f (insert i I) v ≤ f (v i) * soloProduct f I v +
      ∑ j ∈ I, ∑ y, pin y (v i) * pin y (v j) *
        soloProduct (freeWeight f {y}) (I.erase j) v := by
  have hn (j y : Fin m) : 0 ≤ pin y (v i) * pin y (v j) *
      soloProduct (freeWeight f {y}) (I.erase j) v :=
    mul_nonneg (mul_nonneg (pin_nonneg ..) (pin_nonneg ..))
      (solo_nonneg (free_nonneg hf _) _ _)
  by_cases h : ∀ j ∈ I, v j ≠ v i
  · rw [solo_insert hi h f]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ ↦ sum_nonneg fun y _ ↦ hn j y)
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  apply le_add_of_nonneg_of_le (mul_nonneg (hf _) (solo_nonneg hf _ _))
  apply le_trans _ (single_le_sum (fun k _ ↦ sum_nonneg fun y _ ↦ hn k y) hj)
  apply le_trans _ (single_le_sum (fun y _ ↦ hn j y) (mem_univ (v i)))
  rw [solo_pair hi hj he f]
  simp [pin,he]

end
end
end Sudoku.Network
