module

public import Sudoku.CopyBound

/-! # Centred agreements of two independent neighbours of a word

Within a fibre of the original word each neighbour uses every letter
once. Moving one test to a fresh position preserves its expectation.
-/

namespace Sudoku.Network.Agreement
@[expose] public section
open Finset SymbolAction Equiv
open scoped Classical
noncomputable section
variable {m : ℕ} {S : Positions m} {i j : Symbol m} {x : X m}

def g (a b : Fin m) : ℝ := (if a = b then m else 0) - (1 : ℝ)

def tests (S : Positions m) (y z : X m) := ∏ k ∈ S, g (y.val k) (z.val k)

def avg (x : X m) (F : X m → X m → ℝ) :=
  ∑ y, ∑ z, K x y * K x z * F y z

def moment (x : X m) (S : Positions m) := avg x (tests S)

def mixed (x : X m) (S : Positions m) (i j : Symbol m) :=
  avg x fun y z ↦ tests S y z * g (y.val i) (z.val j)

def block (x : X m) (r : Fin m) := univ.filter fun k ↦ x.val k = r

theorem kernel_act (σ : Perm (Symbol m)) (x y : X m) :
    K (act σ x) (act σ y) = K x y := by
  have he : Orthogonal (act σ x) (act σ y) ↔ Orthogonal x y :=
    σ.bijective_comp (fun s ↦ (x.val s,y.val s))
  simp only [K,he]

theorem block_sum {z : X m} (h : Orthogonal x z) (a r : Fin m) :
    ∑ j ∈ block x r, g a (z.val j) = 0 := by
  obtain ⟨k,hk⟩ := h.2 (r,a)
  have hx : x.val k = r := congrArg Prod.fst hk
  have hz : z.val k = a := congrArg Prod.snd hk
  have hc : (block x r).card = m := Letters.occ_all x r
  unfold g
  rw [sum_sub_distrib,sum_eq_single k]
  · simp [hz,hc]
  · intro j hj hn
    have he : a ≠ z.val j := fun e ↦ hn (h.1 (Prod.ext
      (((mem_filter.mp hj).2).trans hx.symm) (e.symm.trans hz.symm)))
    simp [he]
  · simp [block,hx]

theorem mixed_sum (x : X m) (S : Positions m) (i : Symbol m) (r : Fin m) :
    ∑ j ∈ block x r, mixed x S i j = 0 := by
  unfold mixed avg
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  rw [sum_comm]
  apply sum_eq_zero
  intro z _
  by_cases hz : Orthogonal x z
  · simp only [← mul_sum,block_sum hz,mul_zero]
  · simp [K,hz]

theorem mixed_fresh (hi : i ∉ S) (hj : j ∉ S) (he : x.val i = x.val j) :
    mixed x S i j = moment x (insert j S) := by
  have hx : act (swap i j) x = x := by
    apply Subtype.ext
    funext k
    change x.val (swap i j k) = _
    by_cases h : k = i
    · simp [h,he]
    by_cases h' : k = j
    · simp [h',he]
    rw [swap_apply_of_ne_of_ne h h']
  have ht (y z : X m) : tests S (act (swap i j) y) z = tests S y z := by
    apply prod_congr rfl
    intro k hk
    change g (y.val (swap i j k)) _ = _
    rw [swap_apply_of_ne_of_ne (show k ≠ i from fun h ↦ hi (h ▸ hk))
      (show k ≠ j from fun h ↦ hj (h ▸ hk))]
  have hu (y : X m) := kernel_act (swap i j) x y
  simp_rw [hx] at hu
  unfold mixed moment avg
  rw [← (act (swap i j)).sum_comp]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  have hy : (act (swap i j) y).val i = y.val j := by
    change y.val (swap i j i) = _
    simp
  simp only [hu,ht,hy]
  rw [mul_comm (tests S y z),tests,tests,prod_insert hj]
  · simp

theorem mixed_hit (hi : i ∉ S) (hj : j ∈ S) (he : x.val i = x.val j) :
    mixed x S i j = -(2 * moment x S + moment x (S.erase j)) := by
  have hu : mixed x (S.erase j) i j = moment x S := by
    rw [mixed_fresh (notMem_mono (erase_subset j S) hi) (notMem_erase _ _) he,
      insert_erase hj]
  have ht (y z : X m) : tests S y z = g (y.val j) (z.val j) * tests (S.erase j) y z :=
    (mul_prod_erase _ _ hj).symm
  have hh : mixed x S i j = -(moment x S + mixed x (S.erase j) i j + moment x (S.erase j)) := by
    unfold mixed moment avg
    simp only [← sum_add_distrib,← sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    by_cases hy : Orthogonal x y
    · have hn : y.val i ≠ y.val j :=
        fun h ↦ hi ((hy.1 (Prod.ext he h)).symm ▸ hj)
      have ha : g (y.val j) (z.val j) * g (y.val i) (z.val j) =
          -(g (y.val j) (z.val j) + g (y.val i) (z.val j) + 1) := by
        unfold g
        split_ifs with h h'
        · exact (hn (h'.trans h.symm)).elim
        all_goals ring
      rw [ht]
      linear_combination K x y * K x z * tests (S.erase j) y z * ha
    · simp [K,hy]
  rw [hh,hu,two_mul]

theorem block_step {r : Fin m} (hi : i ∈ block x r \ S) :
    ∑ j ∈ block x r \ S, moment x (insert j S) =
      ∑ j ∈ block x r ∩ S, (2 * moment x S + moment x (S.erase j)) := by
  obtain ⟨hb,hn⟩ := mem_sdiff.mp hi
  have he (j) (hj : j ∈ block x r) : x.val i = x.val j :=
    (mem_filter.mp hb).2.trans (mem_filter.mp hj).2.symm
  have hu := mixed_sum x S i r
  rw [← sum_inter_add_sum_sdiff (block x r) S] at hu
  have hf : ∑ j ∈ block x r \ S, mixed x S i j = ∑ j ∈ block x r \ S, moment x (insert j S) :=
    sum_congr rfl fun j hj ↦ mixed_fresh hn (mem_sdiff.mp hj).2 (he j (mem_sdiff.mp hj).1)
  have hh : ∑ j ∈ block x r ∩ S, mixed x S i j =
      ∑ j ∈ block x r ∩ S, -(2 * moment x S + moment x (S.erase j)) :=
    sum_congr rfl fun j hj ↦ mixed_hit hn (mem_inter.mp hj).2 (he j (mem_inter.mp hj).1)
  rw [hf,hh,sum_neg_distrib] at hu
  exact (neg_add_eq_zero.mp hu).symm

end
end
end Sudoku.Network.Agreement
