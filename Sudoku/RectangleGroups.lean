module

public import Sudoku.RectangleCoupling
import Mathlib.Logic.Equiv.Fintype

/-! # A partial group constraint as a mixture of full orthogonality tests -/

namespace Sudoku.Rect
@[expose] public section
open Finset Network SymbolAction
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ}

def ExtendsGroups (f : Placement m h) (x : X m) :=
  ∀ p, x.val (f p) = (p.1.val : ℕ)

abbrev GroupWords (f : Placement m h) := {x : X m // ExtendsGroups f x}

theorem groups_nonempty (hh : h ≤ m) (f : Placement m h) : Nonempty (GroupWords f) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f (forbidden hh) f.injective (forbidden_inj hh)
  refine ⟨⟨act σ (xWord (reference m)),fun p ↦ ?_⟩⟩
  change (reference m (σ (f p))).1.val = _
  rw [hσ,forbidden,Equiv.apply_symm_apply]
  rfl

def groupTest (f : Placement m h) (y : X m) :=
  𝔼 x : GroupWords f, (1 + centred x.val y)

theorem same_groups {f g : Placement m h} {y z : X m}
    (hy : Matches y f) (hz : Matches z g) :
    ∃ σ : Equiv.Perm (Symbol m), act σ y = z ∧ ∀ p, σ (g p) = f p := by
  let E (w : X m) (c : Fin m) : Fibre w.val c ≃ Fin m :=
    Fintype.equivOfCardEq ((w.property c).trans (Fintype.card_fin m).symm)
  let a := groupEquiv y h ⟨f,hy⟩
  let b := groupEquiv z h ⟨g,hz⟩
  choose π hπ using fun c ↦ Equiv.Perm.exists_extending_pair
    (E z c ∘ b c) (E y c ∘ a c) ((E z c).injective.comp (b c).injective)
    ((E y c).injective.comp (a c).injective)
  let u := fill z (fun c ↦ (E z c).trans (π c))
  let v := fill y (E y)
  refine ⟨u.trans v.symm,Subtype.ext (funext fun s ↦
    congrArg Prod.fst (v.apply_symm_apply (u s))),?_⟩
  rintro ⟨r,c⟩
  apply v.injective
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  have ht (w : X m) (p : Orders w) (s : Symbol m) (hw : w.val s = c) :
      fill w p s = (c,p c ⟨s,hw⟩) := by subst c; rfl
  rw [ht z _ _ (hz (r,c)),ht y _ _ (hy (r,c))]
  exact congrArg (Prod.mk c) (hπ c r)

theorem test_invariant {f g : Placement m h} {y z : X m}
    (hy : Matches y f) (hz : Matches z g) : groupTest f y = groupTest g z := by
  obtain ⟨σ,rfl,hσ⟩ := same_groups hy hz
  have he (x : X m) : ExtendsGroups f x ↔ ExtendsGroups g (act σ x) := by
    change _ ↔ ∀ p, (x.val (σ (g p))).val = p.1.val
    simp only [hσ,ExtendsGroups]
  apply Fintype.expect_equiv ((act σ).subtypeEquiv he)
  exact fun x ↦ congrArg (1 + ·) ((coupling_invariant m).symbols σ x.val y).symm

theorem test_permuted (f : Placement m h) (π : BoxOrder m h) (y : X m) :
    groupTest (permuted f π) y = groupTest f y := by
  have he (x : X m) : ExtendsGroups (permuted f π) x ↔ ExtendsGroups f x := by
    refine ⟨fun ha p ↦ ?_,fun ha p ↦ ha (p.1,π p.1 p.2)⟩
    have := ha (p.1,(π p.1).symm p.2)
    simpa [permuted] using this
  exact Fintype.expect_equiv ((Equiv.refl _).subtypeEquiv he) _ _ fun _ ↦ rfl

theorem order_unique (f : Placement m h) (y : X m) (π τ : BoxOrder m h)
    (hπ : Matches y (permuted f π)) (hτ : Matches y (permuted f τ)) : π = τ := by
  funext r
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro c
  have he (ρ : BoxOrder m h) (hρ : Matches y (permuted f ρ)) :
      y.val (f (r,c)) = (ρ r).symm c := by
    simpa [permuted] using hρ (r,(ρ r).symm c)
  exact (he π hπ).symm.trans (he τ hτ)

theorem test_vanish (f : Placement m h) (y : X m)
    (hn : ¬ ∃ π, Matches y (permuted f π)) : groupTest f y = 0 := by
  have hz (x : GroupWords f) : 1 + centred x.val y = 0 := by
    rw [one_add_centred,ite_eq_right]
    intro ho
    have hi (r : Fin h) : Function.Injective (fun c ↦ y.val (f (r,c))) := by
      intro c d he
      exact congrArg Prod.snd (f.injective (ho.injective (Prod.ext
        (Fin.ext ((x.property (r,c)).trans (x.property (r,d)).symm)) he)))
    let e (r : Fin h) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hi r))
    exact hn ⟨fun r ↦ (e r).symm,fun p ↦ (e p.1).apply_symm_apply _⟩
  simp [groupTest,hz]

theorem group_factor (hh : h ≤ m) (f : Placement m h) :
    ∃ L : ℝ, ∀ y : X m, groupTest f y =
      L * 𝔼 π, if Matches y (permuted f π) then (1:ℝ) else 0 := by
  let g : Placement m h := ⟨forbidden hh,forbidden_inj hh⟩
  let z := yWord (reference m)
  have hz : Matches z g := by
    intro p
    change (reference m ((reference m).symm (Fin.castLE hh p.1,p.2))).2 = _
    rw [Equiv.apply_symm_apply]
  refine ⟨groupTest g z * Fintype.card (BoxOrder m h),fun y ↦ ?_⟩
  by_cases he : ∃ π, Matches y (permuted f π)
  · obtain ⟨π,hπ⟩ := he
    have hu (τ : BoxOrder m h) : Matches y (permuted f τ) ↔ τ = π :=
      ⟨fun hτ ↦ order_unique f y τ π hτ hπ,fun h ↦ h.symm ▸ hπ⟩
    rw [← test_permuted f π,test_invariant hπ hz]
    simp [hu,NNRat.smul_def]
  · rw [test_vanish f y he]
    push Not at he
    simp [he]

theorem test_mean [NeZero m] (hh : h ≤ m) (f : Placement m h) (i : Fin m) :
    𝔼 s : Skeleton m, groupTest f (s.val i) = 1 := by
  have := groups_nonempty hh f
  have : Nonempty (Skeleton m) := Fintype.card_pos_iff.mp (skeleton_pos m)
  unfold groupTest
  rw [expect_comm]
  have hz (x : GroupWords f) : (𝔼 s : Skeleton m, centred x.val (s.val i)) = 0 := by
    rw [expect_univ,sum_marginal_zero i (centred x.val) (sum_centred _),smul_zero]
  simp [expect_add_distrib,hz]

theorem forced_sum (f : Placement (k+1) h) (F : (Fin k → X (k+1)) → ℝ) :
    (∑ y, stackDensity f y * F y) = (scale (k+1) k h)⁻¹ *
      ∑ s : Skeleton (k+1), (if Matches (s.val 0) f then (1:ℝ) else 0) *
        F (s.val ∘ Fin.succ) := by
  simp only [stackDensity,ite_mul,one_mul,zero_mul,← sum_filter,mul_sum]
  rw [sum_subtype _ (fun _ ↦ mem_filter.trans (and_iff_right (mem_univ _))),
    sum_subtype _ (fun _ ↦ mem_filter.trans (and_iff_right (mem_univ _)))]
  symm
  exact Fintype.sum_equiv (deleteFirst f) _ _ fun _ ↦ rfl

theorem forced_average (hh : h < k+1) (f : Placement (k+1) h)
    (F : (Fin k → X (k+1)) → ℝ) :
    (𝔼 z : ColumnSample (k+1) k h, sampleDensity f z * F z.2) =
      𝔼 s : Skeleton (k+1), groupTest f (s.val 0) * F (s.val ∘ Fin.succ) := by
  obtain ⟨L,hl⟩ := group_factor hh.le f
  let A (G : (Fin k → X (k+1)) → ℝ) :=
    𝔼 π, ∑ s : Skeleton (k+1), (if Matches (s.val 0) (permuted f π) then (1:ℝ) else 0) *
      G (s.val ∘ Fin.succ)
  let c := (Fintype.card (Fin k → X (k+1)) : ℝ)⁻¹ * (scale (k+1) k h)⁻¹
  let d := (Fintype.card (Skeleton (k+1)) : ℝ)⁻¹ * L
  have left (G : (Fin k → X (k+1)) → ℝ) :
      (𝔼 z : ColumnSample (k+1) k h, sampleDensity f z * G z.2) = c * A G := by
    rw [← univ_product_univ,expect_product,mul_expect]
    apply expect_congr rfl
    intro π _
    rw [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast]
    simp only [sampleDensity,forced_sum,c,mul_assoc]
  have right (G : (Fin k → X (k+1)) → ℝ) :
      (𝔼 s : Skeleton (k+1), groupTest f (s.val 0) * G (s.val ∘ Fin.succ)) = d * A G := by
    simp only [A,d,hl,expect_sum_comm,← expect_mul,expect_univ,NNRat.smul_def,
      NNRat.cast_inv,NNRat.cast_natCast,mul_assoc,← mul_sum]
  have h1 := left (fun _ ↦ 1)
  have h2 := right (fun _ ↦ 1)
  have hf : Feasible (k+1) k h := ⟨hh,Nat.le_succ _,Or.inr (Nat.lt_succ_self _)⟩
  simp only [mul_one,sample_mean hf,test_mean hh.le] at h1 h2
  have ha : A (fun _ ↦ 1) ≠ 0 := right_ne_zero_of_mul (h1 ▸ one_ne_zero)
  rw [left,right,mul_right_cancel₀ ha (h1.symm.trans h2)]

end
end
end Sudoku.Rect
