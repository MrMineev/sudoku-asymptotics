module

public import Sudoku.ProjectedGram

/-! # Conditional counts for balanced words by transpositions -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset Equiv SymbolAction
open scoped Classical
noncomputable section
variable {m : ℕ} {S : Positions m} {i j : Symbol m}

def occ (S : Positions m) (x : X m) (r : Fin m) :=
  (S.filter fun k ↦ x.val k = r).card

theorem occ_all (x : X m) (r : Fin m) : occ univ x r = m := by
  rw [occ,← Fintype.card_subtype]
  exact x.property r

theorem occ_le (S : Positions m) (x : X m) (r : Fin m) : occ S x r ≤ m :=
  (card_le_card (filter_subset_filter (fun k ↦ x.val k = r) (subset_univ S))).trans_eq
    (occ_all x r)

theorem occ_sum (S : Positions m) (x : X m) : ∑ r, occ S x r = S.card := by
  simpa [occ] using sum_fiberwise S x.val (fun _ ↦ (1:ℕ))

theorem occ_free (x : X m) {y : X m} (hy : y ∈ copies S x) (r : Fin m) :
    (Sᶜ.filter fun k ↦ y.val k = r).card = m - occ S x r := by
  have he : S.filter (fun k ↦ x.val k = r) = S.filter (fun k ↦ y.val k = r) :=
    filter_congr fun k hk ↦ by rw [(mem_filter.mp hy).2 k hk]
  have hu : (Sᶜ.filter fun k ↦ y.val k = r) =
      (univ.filter fun k ↦ y.val k = r) \ (S.filter fun k ↦ y.val k = r) := by
    ext; simp; tauto
  rw [hu,card_sdiff_of_subset (filter_subset_filter _ (subset_univ S)),occ,he]
  rw [show (univ.filter fun k ↦ y.val k = r).card = m from occ_all y r]

theorem switch_count (hi : i ∉ S) (hj : j ∉ S) (x : X m) :
    ((copies S x).filter fun y ↦ y.val j = x.val i).card = (copies (insert i S) x).card := by
  apply card_bijective _ (act (swap i j)).bijective
  intro y
  have he (k : Symbol m) (hk : k ∈ S) : (act (swap i j) y).val k = y.val k := by
    change y.val (swap i j k) = _
    rw [swap_apply_of_ne_of_ne (show k ≠ i from fun h ↦ hi (h ▸ hk))
      (show k ≠ j from fun h ↦ hj (h ▸ hk))]
  have ht : (act (swap i j) y).val i = y.val j := by
    change y.val (swap i j i) = _
    simp
  simp only [copies,mem_filter,mem_univ,true_and,forall_mem_insert,ht]
  rw [and_comm,show y.val j = x.val i ↔ x.val i = y.val j from eq_comm]
  exact and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun hk ↦ by rw [he k hk]

theorem copies_step (hi : i ∉ S) (x : X m) :
    (copies S x).card * (m - occ S x (x.val i)) =
      (m^2 - S.card) * (copies (insert i S) x).card := by
  have hc : Sᶜ.card = m^2 - S.card := by simp [card_compl,Symbol]
  calc
    _ = ∑ y ∈ copies S x, (Sᶜ.filter fun k ↦ y.val k = x.val i).card := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun _ hy ↦ (occ_free x hy _).symm
    _ = ∑ j ∈ Sᶜ, ((copies S x).filter fun y ↦ y.val j = x.val i).card := by
      have he (y : X m) : (Sᶜ.filter fun k ↦ y.val k = x.val i).card =
          ∑ k ∈ Sᶜ, if y.val k = x.val i then 1 else 0 := by simp
      simp_rw [he]
      rw [sum_comm]
      simp
    _ = _ := by
      rw [← hc,← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun j hj ↦ switch_count hi (mem_compl.mp hj) x

end
end
end Sudoku.Network.Letters
