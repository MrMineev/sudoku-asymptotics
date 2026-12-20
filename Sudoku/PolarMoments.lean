module

public import Sudoku.Polar

/-! # Squared moment norms depend only on the number of selected words -/

namespace Sudoku.Network
@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ}

def contribution (S : Finset (Fin m)) : ℝ :=
  𝔼 z : Skeleton m, 𝔼 w : Skeleton m, ∏ i ∈ S, absolute m (z.val i) (w.val i)

theorem polar_moment (b : Bool) (S : Finset (Fin m)) :
    rms (moment (polar m b) S) ^ 2 = contribution S := by
  have := words_nonempty m
  rw [rms_sq]
  simp only [moment,sq,expect_mul_expect,← prod_mul_distrib]
  rw [expect_comm]
  apply expect_congr rfl
  intro z _
  rw [expect_comm]
  apply expect_congr rfl
  intro w _
  rw [← prod_mean_on S (fun i j ↦ polar m b (z.val i) j * polar m b (w.val i) j)]
  simp only [polar_gram]

def reorder (p : Equiv.Perm (Fin m)) : Equiv.Perm (Skeleton m) where
  toFun z := ⟨z.val ∘ p,fun s ↦ (z.property s).comp p.injective⟩
  invFun z := ⟨z.val ∘ p.symm,fun s ↦ (z.property s).comp p.symm.injective⟩
  left_inv z := Subtype.ext (funext fun i ↦ congrArg z.val (p.apply_symm_apply i))
  right_inv z := Subtype.ext (funext fun i ↦ congrArg z.val (p.symm_apply_apply i))

theorem contribution_card {S T : Finset (Fin m)} (h : S.card = T.card) :
    contribution S = contribution T := by
  let e := Finset.equivOfCardEq h
  let p := Equiv.extendSubtype (p := fun i ↦ i ∈ S) (q := fun i ↦ i ∈ T) e
  symm
  apply Fintype.expect_equiv (reorder p)
  intro z
  apply Fintype.expect_equiv (reorder p)
  intro w
  rw [← prod_attach,← prod_attach S]
  symm
  apply Fintype.prod_equiv e
  intro i
  change absolute m (z.val (p i.val)) (w.val (p i.val)) = _
  rw [show p i.val = (e i).val from Equiv.extendSubtype_apply_of_mem e _ i.property]

theorem contribution_one (i : Fin m) : contribution {i} = 0 := by
  have ha := spectralMap_invariant (coupling_symm m) (coupling_invariant m)
    (f := abs) (by simp)
  have he (x : X m) : ∑ w : Skeleton m, absolute m x (w.val i) = 0 :=
    sum_marginal_zero i _ (ha.centred x)
  simp only [contribution,prod_singleton,expect_univ,he,smul_zero,sum_const_zero]

def weight (m d : ℕ) : ℝ :=
  if d = 0 then 0 else
  if h : ∃ S : Finset (Fin m), S.card = d then Real.sqrt (contribution h.choose) else 0

theorem weight_card {S : Finset (Fin m)} (hs : S.Nonempty) :
    weight m S.card = Real.sqrt (contribution S) := by
  have h : ∃ T : Finset (Fin m), T.card = S.card := ⟨S,rfl⟩
  rw [weight,ite_eq_right (card_pos.mpr hs).ne',dite_eq_left h,contribution_card h.choose_spec]

theorem weight_zero (m : ℕ) (d : ℕ) (hd : d < 2) : weight m d = 0 := by
  rcases d with _ | d
  · simp [weight]
  have : d = 0 := by omega
  subst d
  unfold weight
  split
  · rfl
  split
  · rename_i h
    obtain ⟨i,hi⟩ := card_eq_one.mp h.choose_spec
    rw [hi,contribution_one,Real.sqrt_zero]
  rfl

theorem polar_rms (b : Bool) (S : Finset (Fin m)) (hs : S.Nonempty) :
    rms (moment (polar m b) S) = weight m S.card := by
  rw [weight_card hs,← polar_moment b,Real.sqrt_sq (rms_nonneg _)]

end
end
end Sudoku.Network
