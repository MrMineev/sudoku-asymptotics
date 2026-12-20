module

public import Sudoku.RectangleActive
import Mathlib.Logic.Equiv.Fintype

/-! # The partial-stack spectrum depends only on the number of selected words -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Network SymbolAction Finset
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ}

def marginal (f : Placement m h) (S : Finset (Fin k)) (x : Fin k → X m) :=
  𝔼 z : ColumnSample m k h, sampleDensity f z * ∏ i ∈ S, polar m false (z.2 i) (x i)

def samplePerm (σ : Equiv.Perm (Symbol m)) (p : Equiv.Perm (Fin k)) :
    Equiv.Perm (ColumnSample m k h) :=
  (Equiv.refl _).prodCongr (p.arrowCongr (act σ))

theorem perm_density {f g : Placement m h} {σ : Equiv.Perm (Symbol m)}
    (he : ∀ a, σ (g a) = f a) (p : Equiv.Perm (Fin k)) (z : ColumnSample m k h) :
    sampleDensity g (samplePerm σ p z) = sampleDensity f z := by
  have ha : Admissible (permuted g z.1) (fun i ↦ act σ (z.2 (p.symm i))) ↔
      Admissible (permuted f z.1) z.2 := by
    have ht (a) : σ (permuted g z.1 a) = permuted f z.1 a := he _
    constructor
    · rintro ⟨h₁,h₂⟩
      constructor
      · intro s i j hij
        apply p.injective
        apply h₁ (σ.symm s)
        change (z.2 (p.symm (p i))).val (σ (σ.symm s)) =
          (z.2 (p.symm (p j))).val (σ (σ.symm s))
        simpa using hij
      · intro i a
        have hh : (z.2 (p.symm (p i))).val (σ (permuted g z.1 a)) ≠ a.2 := h₂ (p i) a
        simpa only [ht,Equiv.symm_apply_apply] using hh
    · rintro ⟨h₁,h₂⟩
      refine ⟨fun s ↦ (h₁ (σ s)).comp p.symm.injective,fun i a ↦ ?_⟩
      change (z.2 (p.symm i)).val (σ (permuted g z.1 a)) ≠ a.2
      rw [ht]
      exact h₂ _ _
  exact if_congr ha rfl rfl

theorem marginal_card (f g : Placement m h) {S T : Finset (Fin k)}
    (hc : S.card = T.card) : rms (marginal f S) = rms (marginal g T) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair g f g.injective f.injective
  let e := Finset.equivOfCardEq hc
  let p := Equiv.extendSubtype (p := fun i ↦ i ∈ S) (q := fun i ↦ i ∈ T) e
  apply congrArg Real.sqrt
  apply Fintype.expect_equiv (p.arrowCongr (act σ))
  intro x
  apply congrArg (· ^ 2)
  apply Fintype.expect_equiv (samplePerm σ p)
  intro z
  rw [perm_density hσ,← prod_attach,← prod_attach T]
  apply congrArg (sampleDensity f z * ·)
  apply Fintype.prod_equiv e
  intro i
  rw [← show p i.val = (e i).val from Equiv.extendSubtype_apply_of_mem e _ i.property]
  simp [samplePerm,(polar_feature m false).symbols]

theorem weighted_gram {I Z : Type} [DecidableEq I] [Fintype I] [Fintype Z] (P : Z → ℝ)
    (S : Finset I) (R : I → Z → X m → ℝ) :
    rms (fun x : I → X m ↦ 𝔼 z, P z * ∏ i ∈ S, R i z (x i))^2 =
      𝔼 z, 𝔼 w, P z * P w * ∏ i ∈ S, 𝔼 j, R i z j * R i w j := by
  have := words_nonempty m
  rw [rms_sq]
  simp only [sq,expect_mul_expect]
  rw [expect_comm]
  apply expect_congr rfl
  intro z _
  rw [expect_comm]
  apply expect_congr rfl
  intro w _
  rw [prod_mean_on S (fun i j ↦ R i z j * R i w j),mul_expect]
  exact expect_congr rfl fun x _ ↦ by rw [prod_mul_distrib,mul_mul_mul_comm]

theorem marginal_gram (f : Placement m h) (S : Finset (Fin k)) :
    rms (marginal f S)^2 =
      𝔼 z : ColumnSample m k h, 𝔼 w : ColumnSample m k h,
        sampleDensity f z * sampleDensity f w * ∏ i ∈ S, absolute m (z.2 i) (w.2 i) := by
  unfold marginal
  rw [weighted_gram (sampleDensity f) S
    (fun i (z : ColumnSample m k h) ↦ polar m false (z.2 i))]
  simp only [polar_gram]

theorem stack_gram (hk : k ≤ m) (f : Placement m h) (T : Finset (Fin k)) :
    rms (stackMoments k f (T.map (Fin.castLEEmb hk))) = rms (marginal f T) := by
  apply (sq_eq_sq₀ (rms_nonneg _) (rms_nonneg _)).mp
  unfold stackMoments responses
  rw [marginal_gram,weighted_gram]
  apply expect_congr rfl
  intro z _
  apply expect_congr rfl
  intro w _
  rw [prod_map]
  apply congrArg (sampleDensity f z * sampleDensity f w * ·)
  apply prod_congr rfl
  intro i _
  change (𝔼 j, stackResponse (i.castLE hk) z j * stackResponse (i.castLE hk) w j) = _
  simp only [stackResponse,Fin.val_castLE,dite_eq_left i.isLt,polar_gram]

def profile (k : ℕ) (f : Placement m h) (d : ℕ) :=
  if h : ∃ S : Finset (Fin k), S.Nonempty ∧ S.card = d then rms (marginal f h.choose) else 0

theorem profile_zero (k : ℕ) (f : Placement m h) : profile k f 0 = 0 := by
  apply dite_eq_right
  rintro ⟨S,hS,h⟩
  exact (card_pos.mpr hS).ne' h

theorem profile_eq (f g : Placement m h) {T : Finset (Fin k)} (ht : T.Nonempty) :
    profile k f T.card = rms (marginal g T) := by
  have he : ∃ S : Finset (Fin k), S.Nonempty ∧ S.card = T.card := ⟨T,ht,rfl⟩
  rw [profile,dite_eq_left he]
  exact marginal_card _ _ he.choose_spec.2

theorem profile_bounds (hk : k ≤ m) (f g : Placement m h) :
    StackBounds (stackMoments k g) (profile k f) := by
  intro S hs
  by_cases hu : ∃ i ∈ S, k ≤ i.val
  · obtain ⟨i,hi,he⟩ := hu
    rw [unused_zero hi he]
    simp [rms]
    unfold profile
    split
    · exact rms_nonneg _
    · exact le_rfl
  push Not at hu
  let e : S ↪ Fin k := ⟨fun i ↦ ⟨i.val.val,hu i.val i.property⟩,
    fun _ _ h ↦ Subtype.ext (Fin.ext (congrArg (Fin.val (n := k)) h))⟩
  let T := S.attach.map e
  have he : T.map (Fin.castLEEmb hk) = S := by
    rw [show T = S.attach.map e from rfl,map_map]
    exact attach_map_val
  have ht : T.Nonempty := hs.attach.map
  rw [← he,stack_gram,card_map,profile_eq _ _ ht]

end
end
end Sudoku.Rect.Stack
