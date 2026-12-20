module

public import Sudoku.RectangleDense
import Mathlib.Tactic.FieldSimp

/-! # Force one unused slot, averaging its letter for unrestricted symbols -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network
open scoped Classical
noncomputable section
variable {m n k h : ℕ} {f : Placement m h} {s : Symbol m}

theorem factor_relabel (a : Fin n ≃ Allowed f s) (l : Fin n → Option (Fin k))
    (hl : ∀ i, ∃! j, l j = some i) (z : Array m k) :
    factor f s z =
      (permMatrix (fun e : Cell n ↦ z (l e.1,(a e.2).val))).permanent / n.factorial := by
  choose v hv hu using (show ∀ i, ∃ j, l j = some i ∧ ∀ r, l r = some i → r = j from hl)
  let b : Fin k ↪ Allowed f s := ⟨fun i ↦ a (v i),fun i j he ↦
    Option.some.inj ((hv i).symm.trans ((congrArg l (a.injective he)).trans (hv j)))⟩
  have he (j) : slot b (a j) = l j := by
    have hs (i) : slot b (a j) = some i ↔ l j = some i := by
      rw [slot_some]
      exact ⟨fun h ↦ (a.injective h : v i = j) ▸ hv i,
        fun h ↦ congrArg a (hu i j h).symm⟩
    cases h : l j with
    | some i => exact (hs i).mpr h
    | none =>
      cases e : slot b (a j) with
      | none => rfl
      | some i => cases h.symm.trans ((hs i).mp e)
  rw [factor_eq b,← Fintype.card_congr a,Fintype.card_fin]
  congr 1
  rw [Matrix.permanent,Matrix.permanent,← Equiv.sum_comp a.permCongr
    (fun σ ↦ ∏ i, expanded b z (σ i) i)]
  apply sum_congr rfl
  intro σ _
  rw [← Equiv.prod_comp a (fun i ↦ expanded b z (a.permCongr σ i) i)]
  simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,expanded,Matrix.of_apply,he]
  rfl

theorem factor_free (hs : s ∉ Set.range f) (e : Fin k ↪ Fin m) (z : Array m k) :
    factor f s z = (permMatrix (unfoldRows e z)).permanent / m.factorial := by
  let a : Fin m ≃ Allowed f s :=
    ⟨fun j ↦ ⟨j,fun p hp ↦ (hs ⟨p,hp⟩).elim⟩,Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩
  exact factor_relabel a (slot e) (fun i ↦
    ⟨e i,(slot_some _ _ _).mpr rfl,fun _ hj ↦ ((slot_some _ _ _).mp hj).symm⟩) z

theorem factor_blocked (f : Placement (n+1) h) (p : Fin h × Fin (n+1))
    (e : Fin k ↪ Fin (n+1)) {d : Fin (n+1)} (hd : slot e d = none)
    (z : Array (n+1) k) :
    factor f (f p) z = (minor (permMatrix (unfoldRows e z)) p.2 d).permanent /
      n.factorial := by
  let a : Fin n → Allowed f (f p) := fun j ↦ ⟨skip p.2 j,fun q h ↦ by
    obtain rfl := f.injective h; exact skip_ne _ _⟩
  have ha : Function.Bijective a := by
    apply (Fintype.bijective_iff_injective_and_card a).mpr
    exact ⟨fun i j he ↦ skip_inj p.2 (congrArg Subtype.val he),by
      rw [Fintype.card_fin,allowed_card,ite_eq_left (show f p ∈ Set.range f from ⟨p,rfl⟩)]
      simp⟩
  have hl (i : Fin k) : ∃! j, slot e (skip d j) = some i := by
    have hn : e i ≠ d := fun he ↦ by cases hd.symm.trans ((slot_some _ _ _).mpr he)
    have h₀ : Equiv.swap 0 d (e i) ≠ 0 := fun he ↦
      hn ((Equiv.swap 0 d).injective (he.trans (Equiv.swap_apply_right _ _).symm))
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero h₀
    have he : e i = skip d j := by simp [skip,hj]
    exact ⟨j,(slot_some _ _ _).mpr he,fun l h ↦
      skip_inj d (((slot_some _ _ _).mp h).symm.trans he)⟩
  exact factor_relabel (Equiv.ofBijective a ha) _ hl z

def fixSlot (A : Square ℂ m) (d j : Fin m) : Square ℂ m :=
  Matrix.of fun r i ↦ if i = d ∧ r ≠ j then 0 else A r i

theorem fixSlot_perm (A : Square ℂ (n+1)) (d j : Fin (n+1)) :
    (fixSlot A d j).permanent = A j d * (minor A j d).permanent := by
  rw [expand_change (A := A) (j := d) (B := fixSlot A d j)
    (fun r i hi ↦ by simp [fixSlot,hi]),sum_eq_single j]
  · simp [fixSlot]
  · intro r _ hr; simp [fixSlot,hr]
  · simp

theorem dummy_weights (f : Placement m h) (s : Symbol m) (e : Fin k ↪ Fin m)
    {d : Fin m} (hd : slot e d = none) {z : Array m k} (hz : ∀ j, ‖z (none,j)‖ = 1) :
    ∃ w : Fin m → ℂ, (∑ j, ‖w j‖) = 1 ∧ (∀ j, permits f s j → ‖w j‖ ≤ (m:ℝ)⁻¹) ∧
      ∀ L : Fin k → Fin m → ℂ,
      factor f s (modify z L) =
        ∑ j, w j * ((fixSlot (permMatrix (unfoldRows e (modify z L))) d j).permanent /
          (m-1).factorial) := by
  cases m with
  | zero => exact Fin.elim0 d
  | succ n =>
    by_cases hs : s ∈ Set.range f
    · obtain ⟨p,rfl⟩ := hs
      refine ⟨fun j ↦ if j = p.2 then (z (none,j))⁻¹ else 0,by simp [apply_ite norm,hz],?_,?_⟩
      · intro j hj
        simp only [ite_eq_right (hj p rfl),norm_zero]
        positivity
      intro L
      rw [factor_blocked f p e hd,sum_eq_single p.2]
      · simp only [ite_true,Nat.succ_sub_one]
        rw [fixSlot_perm,← mul_div_assoc,← mul_assoc,
          show permMatrix (unfoldRows e (modify z L)) p.2 d = z (none,p.2) by
            simp [permMatrix,unfoldRows,hd,modify],inv_mul_cancel₀
            (norm_ne_zero_iff.mp (by simp [hz])),one_mul]
      · intro j _ hj; simp [hj]
      · simp
    refine ⟨fun _ ↦ (↑(n+1 : ℕ) : ℂ)⁻¹,?_,by simp only [norm_inv,Complex.norm_natCast,le_refl,implies_true],?_⟩
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,norm_inv,Complex.norm_natCast,
        mul_inv_cancel₀ (by positivity)]
    intro L
    rw [factor_free hs e,expand_column _ d,← mul_sum,← sum_div]
    simp only [fixSlot_perm,Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul]
    field_simp

theorem dummy_average (f : Placement m h) (s : Symbol m) (e : Fin k ↪ Fin m)
    {d : Fin m} (hd : slot e d = none) {z : Array m k} (hz : ∀ j, ‖z (none,j)‖ = 1) :
    ∃ w : Fin m → ℂ, (∑ j, ‖w j‖) = 1 ∧ ∀ L : Fin k → Fin m → ℂ,
      factor f s (modify z L) =
        ∑ j, w j * ((fixSlot (permMatrix (unfoldRows e (modify z L))) d j).permanent /
          (m-1).factorial) := by
  obtain ⟨w,hw,_,he⟩ := dummy_weights f s e hd hz
  exact ⟨w,hw,he⟩

end
end
end Sudoku.Rect.Stack
