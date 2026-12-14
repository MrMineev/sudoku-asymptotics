module

public import Sudoku.SparseCumulants
import Mathlib.Tactic.Tauto

/-! # Mixed derivatives mark distinct factors of a product -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {n : ℕ}

def markedProduct (s : Finset I) (b : I → J) (z : J → ℂ) := ∏ i ∈ s, (1 + z (b i))

def marks (s : Finset I) (b : I → J) (t : Fin n → J) (p : Fin n → I) :=
  Function.Injective p ∧ ∀ j, p j ∈ s ∧ b (p j) = t j

omit [Fintype I] [DecidableEq I] in
theorem marked_smooth (s : Finset I) (b : I → J) (n : ℕ) :
    ContDiff ℂ n (markedProduct s b) := by
  unfold markedProduct
  apply AnalyticOnNhd.contDiff
  intro x _
  apply analyticAt_fun_prod
  intro i _
  exact analyticAt_const.fun_add
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) (b i)).analyticAt x)

omit [Fintype I] in
theorem marked_step (s : Finset I) (b : I → J) (e : J) (z : J → ℂ) :
    fderiv ℂ (markedProduct s b) z (Pi.single e 1) =
      ∑ i ∈ s with b i = e, markedProduct (s.erase i) b z := by
  have hd (i : I) : HasFDerivAt (fun x : J → ℂ ↦ 1 + x (b i))
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) (b i)) z :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) (b i)).hasFDerivAt).const_add 1
  unfold markedProduct
  rw [(HasFDerivAt.finsetProd (u := s) (fun i _ ↦ hd i)).fderiv,
    _root_.sum_apply,sum_filter]
  apply sum_congr rfl
  intro i _
  simp [Pi.single_apply]

omit [Fintype J] in
private theorem mark_sum (s : Finset I) (b : I → J) (t : Fin (n+1) → J) :
    (∑ p : Fin (n+1) → I, if marks s b t p then (1:ℂ) else 0) =
      ∑ i ∈ s with b i = t (Fin.last n),
        ∑ p : Fin n → I, if marks (s.erase i) b (Fin.init t) p then (1:ℂ) else 0 := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) ↦ I))
    (fun p ↦ if marks s b t p then (1:ℂ) else 0),Fintype.sum_prod_type]
  conv_rhs => rw [← univ_inter (s.filter _),← filter_mem_eq_inter]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro p _
  change (if marks s b t (Fin.snoc p i) then (1:ℂ) else 0) = _
  have he : marks s b t (Fin.snoc p i) ↔
      i ∈ s.filter (fun j ↦ b j = t (Fin.last n)) ∧ marks (s.erase i) b (Fin.init t) p := by
    simp only [marks,Fin.snoc_injective_iff,Fin.forall_fin_succ',Fin.snoc_castSucc,
      Fin.snoc_last,mem_filter,mem_erase,Fin.init,Set.mem_range,not_exists,forall_and]
    tauto
  simp only [he,ite_and]

theorem marked_jet (s : Finset I) (b : I → J) (t : Fin n → J) :
    mixedJet (markedProduct s b) t =
      ∑ p : Fin n → I, if marks s b t p then (1:ℂ) else 0 := by
  induction n generalizing s with
  | zero =>
    simp [mixedJet,iteratedFDeriv_zero_apply,markedProduct,marks,Function.Injective]
  | succ n ih =>
    let e := t (Fin.last n)
    let L := ContinuousLinearMap.apply ℂ ℂ (Pi.single e 1 : J → ℂ)
    have hd : ContDiff ℂ n (fderiv ℂ (markedProduct s b)) :=
      (marked_smooth s b (n+1)).fderiv_right (by simp)
    have he : L ∘ fderiv ℂ (markedProduct s b) =
        fun z ↦ ∑ i ∈ s with b i = e, markedProduct (s.erase i) b z :=
      funext (marked_step s b e)
    rw [mark_sum]
    simp_rw [← ih]
    unfold mixedJet
    rw [iteratedFDeriv_succ_apply_right]
    change L.compContinuousMultilinearMap (iteratedFDeriv ℂ n (fderiv ℂ (markedProduct s b)) 0)
      (fun i ↦ Pi.single (Fin.init t i) 1) = _
    rw [← L.iteratedFDeriv_comp_left hd.contDiffAt le_rfl,he,
      iteratedFDeriv_sum (fun i _ ↦ marked_smooth (s.erase i) b n),
      Finset.sum_apply,_root_.sum_apply]

end
end
end Sudoku.Mesh
