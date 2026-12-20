module

public import Sudoku.Features
public import Sudoku.BandEstimate
import Mathlib.Tactic.Ring

/-! # From single-skeleton operator estimates to the Sudoku limit -/

namespace Sudoku.Network
@[expose] public section
open Finset Function Filter
open scoped BigOperators Classical
noncomputable section
variable {m : ℕ} {J : Type} [Fintype J] [Nonempty J]

theorem line_mean (o : Orientation m) (i : Fin m) (f : Tensor (Fin m) J) :
    (𝔼 x, f (line o i x)) = 𝔼 y, f y := by
  let p := ((o.arrowCongr (Equiv.refl J)).trans (Equiv.curry _ _ _)).trans
    (Equiv.piSplitAt i (fun _ ↦ Fin m → J))
  apply (Fintype.expect_equiv p _ (fun z ↦ f z.1) (fun _ ↦ rfl)).trans
  rw [← univ_product_univ,expect_product]
  simp

omit [Fintype J] [Nonempty J] in
theorem line_update (o : Orientation m) (e : Cell m) (x : Cell m → J) (j : J) :
    line o (src o e) (update x e j) = update (line o (src o e) x) (dst o e) j := by
  ext k
  by_cases hk : k = dst o e
  · subst k
    rw [update_self,line,show o.symm (src o e,dst o e) = e from o.symm_apply_apply e,update_self]
  have h : o.symm (src o e,k) ≠ e := fun he ↦ hk (congrArg Prod.snd (o.symm_apply_eq.mp he))
  rw [update_of_ne hk,line,line,update_of_ne h]

omit [Fintype J] [Nonempty J] in
theorem vertex_free (o : Orientation m) (L : Feature m J) (E : Finset (Cell m))
    (i : Fin m) (e : Cell m) (h : src o e ≠ i) : Free (vertex o L E i) e := by
  intro x j
  have he (k : Fin m) : o.symm (i,k) ≠ e :=
    fun he ↦ h (congrArg Prod.fst (o.symm_apply_eq.mp he).symm)
  unfold vertex
  apply congrArg (moment L _)
  ext k
  rw [line,line,update_of_ne (he k)]

def LocalBounds (L : Feature m J) (w : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ S : Finset (Fin m), S.Nonempty →
    rms (moment L S) ≤ w S.card ∧ ∀ k ∈ S, FlatBound (moment L S) k (c^2 * w S.card)

variable {L R : Feature m J} {w : ℕ → ℝ} {c : ℝ} {E : Finset (Cell m)}

theorem vertex_rms (o : Orientation m) (h : LocalBounds L w c) {i : Fin m}
    (hi : i ∈ E.image (src o)) :
    rms (vertex o L E i) ≤ w (neighbours (src o) (dst o) E i).card := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  let S := neighbours (src o) (dst o) E (src o e)
  have hs : dst o e ∈ S := mem_image_of_mem _ (mem_filter.mpr ⟨he,rfl⟩)
  have hr : rms (vertex o L E (src o e)) = rms (moment L S) :=
    congrArg Real.sqrt (line_mean o (src o e) (fun y ↦ moment L S y ^ 2))
  exact hr.le.trans (h S ⟨_,hs⟩).1

theorem vertex_flat (o : Orientation m) (h : LocalBounds L w c) {e : Cell m}
    (he : e ∈ E) : FlatBound (vertex o L E (src o e)) e
      (c^2 * w (neighbours (src o) (dst o) E (src o e)).card) := by
  let S := neighbours (src o) (dst o) E (src o e)
  have hs : dst o e ∈ S := mem_image_of_mem _ (mem_filter.mpr ⟨he,rfl⟩)
  intro u
  simp only [vertex,line_update]
  exact (line_mean o (src o e)
    (fun y ↦ (𝔼 j, moment L S (update y (dst o e) j) * u j)^2)).le.trans
    ((h S ⟨_,hs⟩).2 _ hs u)

private theorem oriented (o p : Orientation m) (hp : src p = dst o)
    (hl : LocalBounds L w c) (hr : LocalBounds R w c) (E : Finset (Cell m)) :
    |𝔼 x, (∏ i ∈ E.image (src o), vertex o L E i x) *
        ∏ j ∈ E.image (src p), vertex p R E j x| ≤
      (c^2)^(E.image (src o)).card *
        (vertexProduct w (src o) (dst o) E * vertexProduct w (src p) (dst p) E) := by
  let a (i) := c^2 * w (neighbours (src o) (dst o) E i).card
  have ha (i) (hi : i ∈ E.image (src o)) : 0 ≤ a i :=
    mul_nonneg (sq_nonneg _) ((rms_nonneg _).trans (vertex_rms o hl hi))
  apply le_trans (stars (v := src o) (u := dst o) o.injective ha
    (fun i _ ↦ vertex_free o L E i) (fun j _ e h ↦ vertex_free p R E j e (hp ▸ h)) ?_)
  · rw [← mul_assoc,vertexProduct,vertexProduct]
    have hprod : ∏ i ∈ E.image (src o), a i =
        (c^2)^(E.image (src o)).card *
          ∏ i ∈ E.image (src o), w (neighbours (src o) (dst o) E i).card := by
      simp only [a,prod_mul_distrib,prod_const]
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ ↦ rms_nonneg _) (fun _ hi ↦ vertex_rms p hr hi))
      (prod_nonneg ha)
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact ⟨e,rfl,hp ▸ mem_image_of_mem (src p) he,vertex_flat o hl he⟩

/-- Use both orientations and take the geometric mean of the bounds. -/
theorem diagram_control [NeZero m] (hc : 0 ≤ c) (hf : Factors L R)
    (hl : LocalBounds L w c) (hr : LocalBounds R w c) : DiagramControl m w c := by
  intro E _
  let P := leftProduct w E * rightProduct w E
  have hp : 0 ≤ P := mul_nonneg
    (prod_nonneg fun _ hi ↦ (rms_nonneg _).trans (vertex_rms (row m) hl hi))
    (prod_nonneg fun _ hi ↦ (rms_nonneg _).trans (vertex_rms (col m) hr hi))
  have h₁ : |diagram E| ≤ (c^2)^(sizes E).1 * P := by
    rw [diagram_network hf]
    exact oriented (row m) (col m) rfl hl hr E
  have h₂ : |diagram E| ≤ (c^2)^(sizes E).2 * P := by
    rw [diagram_network hf]
    simp_rw [mul_comm (∏ i ∈ E.image Prod.fst, vertex (row m) L E i _)]
    unfold P
    rw [mul_comm (leftProduct w E)]
    exact oriented (col m) (row m) rfl hr hl E
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg hc _) hp)
  rw [sq]
  apply (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans
  change _ ≤ (c ^ ((sizes E).1 + (sizes E).2) * P)^2
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,pow_add]
  exact le_of_eq (by ring)

def Certificate (m : ℕ) (c D : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (L R : Feature m J) (w : ℕ → ℝ),
    Factors L R ∧ (∀ d < 2, w d = 0) ∧ energy w m ≤ D^2 ∧
    LocalBounds L w c ∧ LocalBounds R w c

theorem statement_of_local_bounds {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : ∀ᶠ m : ℕ in atTop, Certificate m (C/m) D) : SudokuTarget.Statement := by
  apply statement_of_graph_estimate
  apply graphs_of_energy hc hd
  filter_upwards [eventually_ge_atTop 1,h] with m hm h
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨J,_,_,L,R,w,hf,hw,he,hl,hr⟩ := h
  exact ⟨w,hw,he,diagram_control (by positivity) hf hl hr⟩

end
end
end Sudoku.Network
