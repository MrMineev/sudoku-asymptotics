module

public import Sudoku.RectangleGroups
public import Sudoku.RectangleRoot
import Mathlib.Tactic.Ring

/-! # Dominate forced-word moments by two consecutive square moments -/

namespace Sudoku.Rect
@[expose] public section
open Finset Network SymbolAction Function
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ}

def adjacent (m d : ℕ) := Network.weight m d ^ 2 + Network.weight m (d+1) ^ 2

def pinned (i : Fin m) (S : Finset (Fin m)) (w : X m) : Tensor (Fin m) (X m) :=
  fun x ↦ 𝔼 s : Skeleton m, (1 + centred w (s.val i)) *
    ∏ j ∈ S, polar m true (s.val j) (x j)

theorem pinned_constant (i : Fin m) (S : Finset (Fin m)) (w v : X m) :
    rms (pinned i S w) = rms (pinned i S v) := by
  obtain ⟨σ,rfl⟩ := relabel_transitive w v
  apply congrArg Real.sqrt
  apply Fintype.expect_equiv ((Equiv.refl _).arrowCongr (act σ))
  intro x
  apply congrArg (· ^ 2)
  apply Fintype.expect_equiv (permuteSkeleton σ)
  intro s
  exact congrArg₂ (· * ·) (congrArg (1 + ·) ((coupling_invariant m).symbols σ w _).symm)
    (prod_congr rfl fun j _ ↦ ((polar_feature m true).symbols σ _ _).symm)

theorem root_pair (w y : X m) :
    1 + centred w y = 𝔼 j, (1 + polar m false w j) * (1 + polar m true y j) := by
  have := words_nonempty m
  have hz (b : Bool) (x : X m) : (𝔼 j, polar m b x j) = 0 := by
    rw [expect_univ,(polar_feature m b).centred,smul_zero]
  simp only [add_mul,mul_add,one_mul,mul_one,expect_add_distrib,hz,
    Fintype.expect_const,zero_add,add_zero]
  rw [polar_factors m]

theorem pinned_bound {i : Fin m} {S : Finset (Fin m)} (hi : i ∉ S) (hs : S.Nonempty)
    (w : X m) : rms (pinned i S w) ^ 2 ≤ adjacent m S.card := by
  have := words_nonempty m
  let M := moment (polar m true)
  let v (x : Fin m → X m) (t : X m) := M S x + M (insert i S) (update x i t)
  have he (x : Fin m → X m) (t : X m) :
      M (insert i S) (update x i t) = 𝔼 s : Skeleton m, polar m true (s.val i) t *
        ∏ j ∈ S, polar m true (s.val j) (x j) := by
    apply expect_congr rfl
    intro s _
    rw [prod_insert hi,update_self]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj ↦ by
      rw [update_of_ne (ne_of_mem_of_not_mem hj hi)])
  have hp (x : Fin m → X m) (y : X m) :
      pinned i S y x = 𝔼 t, (1 + polar m false y t) * v x t := by
    simp only [pinned,root_pair,expect_mul]
    rw [expect_comm]
    apply expect_congr rfl
    intro t _
    unfold v
    rw [he]
    unfold M moment
    rw [← expect_add_distrib,mul_expect]
    exact expect_congr rfl fun s _ ↦ by ring
  have hz (x : Fin m → X m) : (𝔼 t, M (insert i S) (update x i t)) = 0 := by
    simp_rw [he]
    rw [expect_comm]
    have h (y : X m) : (𝔼 j, polar m true y j) = 0 := by
      rw [expect_univ,(polar_feature m true).centred,smul_zero]
    simp [← expect_mul,h]
  have hv (x) : (𝔼 t, v x t ^ 2) =
      M S x ^ 2 + 𝔼 t, M (insert i S) (update x i t)^2 := by
    simp only [v,add_sq,expect_add_distrib,← mul_expect,hz,Fintype.expect_const,
      mul_zero,add_zero]
  calc
    _ = 𝔼 y, rms (pinned i S y) ^ 2 := by simp_rw [pinned_constant i S _ w]; simp
    _ ≤ 𝔼 x, 𝔼 t, v x t ^ 2 := by
      simp_rw [rms_sq,hp]
      rw [expect_comm]
      exact expect_le_expect fun x _ ↦ root_contract (v x)
    _ = _ := by
      simp_rw [hv]
      rw [expect_add_distrib,resample i (fun x ↦ M (insert i S) x ^ 2),← rms_sq,← rms_sq]
      simp only [M,polar_rms true S hs,polar_rms true _ (insert_nonempty i S),
        card_insert_of_notMem hi,adjacent]

theorem mixture_sq {A B : Type} [Fintype A] [Fintype B] [Nonempty A] (F : A → B → ℝ)
    {c : ℝ} (hf : ∀ a, rms (F a) ^ 2 ≤ c) : rms (fun x ↦ 𝔼 a, F a x) ^ 2 ≤ c := by
  rw [rms_sq]
  calc
    _ ≤ 𝔼 x, 𝔼 a, F a x ^ 2 := expect_le_expect fun x _ ↦ by
      simpa using expect_mul_sq_le_sq_mul_sq univ (fun a ↦ F a x) (fun _ ↦ 1)
    _ ≤ c := by
      rw [expect_comm]
      exact expect_le univ_nonempty fun a _ ↦ (rms_sq (F a)).symm.le.trans (hf a)

theorem unused_zero {f : Placement m h} {S : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ S) (hk : k ≤ i.val) : stackMoments k f S = 0 := by
  have he (x : Fin m → X m) (z : ColumnSample m k h) :
      ∏ j ∈ S, stackResponse j z (x j) = 0 :=
    prod_eq_zero hi (by simp [stackResponse,not_lt.mpr hk])
  funext x
  simp [stackMoments,responses,he]

theorem forced_bound (hh : h < k+1) (f : Placement (k+1) h)
    {S : Finset (Fin (k+1))} (hs : S.Nonempty) :
    rms (stackMoments k f S) ^ 2 ≤ adjacent (k+1) S.card := by
  by_cases hu : ∃ i ∈ S, k ≤ i.val
  · obtain ⟨i,hi,hk⟩ := hu
    rw [unused_zero hi hk,rms_sq]
    simp [adjacent]
    positivity
  push Not at hu
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair Fin.castSucc Fin.succ
    (Fin.castSucc_injective k) (Fin.succ_injective k)
  let T := S.map π.toEmbedding
  have he (i) (hi : i ∈ S) : π i = (⟨i.val,hu i hi⟩ : Fin k).succ :=
    hπ ⟨i.val,hu i hi⟩
  have h0 : 0 ∉ T := by
    intro hin
    obtain ⟨i,hi,h⟩ := mem_map.mp hin
    exact Fin.succ_ne_zero _ ((he i hi).symm.trans h)
  let e := π.arrowCongr (Equiv.refl (X (k+1)))
  have ha (x : Fin (k+1) → X (k+1)) :
      stackMoments k f S x = 𝔼 w : GroupWords f, pinned 0 T w.val (e x) := by
    let G (y : Fin k → X (k+1)) := ∏ i ∈ S,
      stackResponse i ((1 : BoxOrder (k+1) h),y) (x i)
    refine (forced_average hh f G).trans ?_
    simp only [groupTest,expect_mul]
    rw [expect_comm]
    apply expect_congr rfl
    intro w _
    apply expect_congr rfl
    intro s _
    apply congrArg ((1 + centred w.val (s.val 0)) * ·)
    unfold T G
    rw [prod_map]
    apply prod_congr rfl
    intro i hi
    have hx : e x (π i) = x i := by simp [e]
    rw [Equiv.coe_toEmbedding,hx,he i hi,stackResponse,dite_eq_left (hu i hi)]
    rfl
  have := groups_nonempty hh.le f
  rw [rms_sq]
  refine (Fintype.expect_equiv e _
    (fun x ↦ (𝔼 w : GroupWords f, pinned 0 T w.val x)^2) (fun x ↦ congrArg (· ^ 2) (ha x))).le.trans ?_
  rw [← rms_sq,← show T.card = S.card from card_map _]
  exact mixture_sq (fun w : GroupWords f ↦ pinned 0 T w.val)
    (fun w ↦ pinned_bound h0 hs.map w.val)

end
end
end Sudoku.Rect
