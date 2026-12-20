module

public import Sudoku.RectangleGraphs
public import Sudoku.Asymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # One-sided contraction for arbitrary stack moments -/

namespace Sudoku.Rect
@[expose] public section
open Finset Network Filter Real
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ}

abbrev Moments (m : ℕ) := Finset (Fin m) → Tensor (Fin m) (X m)

def StackBounds (G : Moments m) (v : ℕ → ℝ) :=
  ∀ S : Finset (Fin m), S.Nonempty → rms (G S) ≤ v S.card

def stackVertex (G : Fin m → Moments m) (E : Finset (Cell m)) (j : Fin m) :
    Tensor (Cell m) (X m) :=
  fun x ↦ G j (neighbours Prod.snd Prod.fst E j) (Network.line (Network.col m) j x)

def networkTerm (G : Fin m → Moments m) (E : Finset (Cell m)) :=
  𝔼 x, (∏ i ∈ E.image Prod.fst, vertex (Network.row m) (polar m false) E i x) *
    ∏ j ∈ E.image Prod.snd, stackVertex G E j x

def networkSum (G : Fin m → Moments m) :=
  ∑ E ∈ (univ : Finset (Cell m)).powerset, networkTerm G E

variable {G : Fin m → Moments m} {v : ℕ → ℝ}

theorem stack_free (E : Finset (Cell m)) (j : Fin m) (e : Cell m) (h : e.2 ≠ j) :
    Free (stackVertex G E j) e := by
  intro x t
  unfold stackVertex
  apply congrArg (G j _)
  funext i
  exact Function.update_of_ne (show (i,j) ≠ e from fun he ↦ h (congrArg Prod.snd he).symm) _ _

theorem stack_rms (hv : ∀ j, StackBounds (G j) v)
    {E : Finset (Cell m)} {j : Fin m} (hj : j ∈ E.image Prod.snd) :
    rms (stackVertex G E j) ≤ v (neighbours Prod.snd Prod.fst E j).card := by
  have := words_nonempty m
  let S := neighbours Prod.snd Prod.fst E j
  have hs : S.Nonempty := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    exact ⟨_,mem_image_of_mem Prod.fst (mem_filter.mpr ⟨he,rfl⟩)⟩
  exact (congrArg Real.sqrt (line_mean (Network.col m) j (fun y ↦ G j S y ^ 2))).le.trans (hv j S hs)

theorem one_sided (hm : 8 ≤ m) (hv : ∀ j, StackBounds (G j) v)
    (S : Finset (Finset (Cell m))) :
    OneSided S (networkTerm G) (Network.weight m) v ((4/(m:ℝ))^2) := by
  let _ : NeZero m := ⟨by omega⟩
  have := words_nonempty m
  have hl : LocalBounds (polar m false) (Network.weight m) (4/m) :=
    (polar_feature _ _).local_bounds hm fun T ht ↦ (polar_rms _ T ht).le
  intro E _
  let a (i) := (4/(m:ℝ))^2 * Network.weight m (neighbours Prod.fst Prod.snd E i).card
  have ha (i) (hi : i ∈ E.image Prod.fst) : 0 ≤ a i :=
    mul_nonneg (sq_nonneg _) ((rms_nonneg _).trans (vertex_rms (Network.row m) hl hi))
  unfold networkTerm
  apply le_trans (stars (v := Prod.fst) (u := Prod.snd) (Network.row m).injective ha
    (fun i _ ↦ vertex_free (Network.row m) (polar m false) E i)
    (fun j _ ↦ stack_free E j) ?_)
  · rw [← mul_assoc]
    have h : ∏ i ∈ E.image Prod.fst, a i =
        ((4/(m:ℝ))^2)^(E.image Prod.fst).card * leftProduct (Network.weight m) E := by
      simp only [a,leftProduct,vertexProduct,prod_mul_distrib,prod_const]
    rw [← h]
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ ↦ rms_nonneg _) (fun _ hj ↦ stack_rms hv hj)) (prod_nonneg ha)
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact ⟨e,rfl,mem_image_of_mem _ he,vertex_flat (Network.row m) hl he⟩

def ActiveEnergy (G : Fin m → Moments m) (v : ℕ → ℝ) (D : ℝ) :=
  OnSupport (univ : Finset (Cell m)).powerset (networkTerm G) v D

theorem network_error (hm : 8 ≤ m) {R D : ℝ} (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hw : W m ≤ R^2) (hv : ∀ j, StackBounds (G j) v)
    (he : ActiveEnergy G v D) (hx : (4/(m:ℝ))^2 * R * exp (exp 1 * D) ≤ 1/2) :
    |networkSum G - 1| ≤ 2 * ((4/(m:ℝ))^2 * R * exp (exp 1 * D)) := by
  let _ : NeZero m := ⟨by omega⟩
  have := words_nonempty m
  have h : networkTerm G ∅ = 1 := by simp [networkTerm]
  rw [networkSum,← add_sum_erase _ _ (empty_mem_powerset _),h,add_sub_cancel_left]
  rw [W_eq_energy] at hw
  exact (abs_sum_le_sum_abs _ _).trans (asymmetric_sum (by omega) (sq_nonneg _) hr hd
    (restricted_band (by omega) (weight_zero m) hw) (fun E _ ↦ he E (mem_powerset.mpr
      (subset_univ _))) (one_sided hm hv _)
    (fun E h ↦ nonempty_iff_ne_empty.mpr (mem_erase.mp h).1) hx)

theorem network_uniform (D : ℝ) (hd : 0 ≤ D) :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∀ (G : Fin m → Moments m) (v : ℕ → ℝ),
      (∀ j, StackBounds (G j) v) → ActiveEnergy G v D →
      |networkSum G - 1| ≤ C / (m:ℝ)^2 := by
  obtain ⟨B,hB⟩ := W_bounded
  let R := √|B|
  let C := 16 * R * exp (exp 1 * D)
  have ht : Tendsto (fun m : ℕ ↦ C / (m:ℝ)^2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine ⟨2*C,?_⟩
  filter_upwards [eventually_ge_atTop 8,hB,ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with m hm hb hx G v hv he
  have h : (4/(m:ℝ))^2 * R * exp (exp 1 * D) = C / (m:ℝ)^2 := by
    unfold C
    ring
  have hw : W m ≤ R^2 := by
    rw [show R^2 = |B| from Real.sq_sqrt (abs_nonneg _)]
    exact hb.trans (le_abs_self _)
  rw [mul_div_assoc,← h]
  exact network_error hm (Real.sqrt_nonneg _) hd hw hv he (h.le.trans hx.le)

end
end
end Sudoku.Rect
