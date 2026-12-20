module

public import Sudoku.WholeExpansion
import Mathlib.Tactic.Ring

/-! # Uniform fourth-order dependence error for whole-box rectangles -/

namespace Sudoku.Whole
public section
open Network Rect Finset Filter Real
open scoped Classical BigOperators
noncomputable section
variable {m l k : ℕ} {E : Finset (Cell m)} {w v : ℕ → ℝ}

theorem node_free (o : Orientation m) (k : ℕ) (b : Bool) (E : Finset (Cell m))
    (i : Fin m) (e : Cell m) (h : src o e ≠ i) : Free (node o k b E i) e := by
  intro x j
  have he (r : Fin m) : o.symm (i,r) ≠ e :=
    fun he ↦ h (congrArg Prod.fst (o.symm_apply_eq.mp he).symm)
  unfold node
  apply congrArg (moments k b _)
  funext r
  exact Function.update_of_ne (he r) _ _

theorem node_norm (o : Orientation m) {b : Bool} (hw : StackBounds (m := m) (moments k b) w)
    {i : Fin m} (hi : i ∈ E.image (src o)) :
    rms (node o k b E i) ≤ w (neighbours (src o) (dst o) E i).card := by
  have := words_nonempty m
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  let S := neighbours (src o) (dst o) E (src o e)
  have hs : dst o e ∈ S := mem_image_of_mem _ (mem_filter.mpr ⟨he,rfl⟩)
  exact (congrArg Real.sqrt (line_mean o (src o e) (fun y ↦ moments k b S y ^ 2))).le.trans
    (hw S ⟨_,hs⟩)

theorem contraction (hm : 8 ≤ m) (hw : StackBounds (m := m) (moments k false) w)
    (hv : StackBounds (m := m) (moments l true) v) (S : Finset (Finset (Cell m))) :
    OneSided S (term l k) w v ((4/(m:ℝ))^2) := by
  have := words_nonempty m
  intro E _
  let a (i) := (4/(m:ℝ))^2 * w (neighbours Prod.fst Prod.snd E i).card
  have ha (i) (hi : i ∈ E.image Prod.fst) : 0 ≤ a i :=
    mul_nonneg (sq_nonneg _) ((rms_nonneg _).trans (node_norm (Network.row m) hw hi))
  unfold term
  apply le_trans (stars (v := Prod.fst) (u := Prod.snd) (Network.row m).injective ha
    (fun i _ ↦ node_free (Network.row m) k false E i)
    (fun j _ ↦ node_free (Network.col m) l true E j) ?_)
  · rw [← mul_assoc]
    have h : ∏ i ∈ E.image Prod.fst, a i =
        ((4/(m:ℝ))^2)^(E.image Prod.fst).card * leftProduct w E := by
      simp only [a,leftProduct,vertexProduct,prod_mul_distrib,prod_const]
    rw [← h]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ rms_nonneg _)
      (fun _ hj ↦ node_norm (Network.col m) hv hj)) (prod_nonneg ha)
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  refine ⟨e,rfl,mem_image_of_mem _ he,?_⟩
  let T := neighbours Prod.fst Prod.snd E e.1
  have ht : e.2 ∈ T := mem_image_of_mem _ (mem_filter.mpr ⟨he,rfl⟩)
  intro u
  unfold node
  simp_rw [show ∀ x j, Network.line (Network.row m) e.1 (Function.update x e (j : X m)) =
    Function.update (Network.line (Network.row m) e.1 x) e.2 j from line_update (Network.row m) e]
  exact (line_mean (Network.row m) e.1
    (fun y ↦ (𝔼 j, moments k false T (Function.update y e.2 j) * u j)^2)).le.trans
    (moment_flat hm hw ht u)

theorem support (hn : term l k E ≠ 0) :
    (E.image Prod.fst).card ≤ l ∧ (E.image Prod.snd).card ≤ k := by
  have pad (o : Orientation m) (d : ℕ) (b : Bool) {e : Cell m} (he : e ∈ E)
      (hd : d ≤ (dst o e).val) (x : Cell m → X m) :
      ∏ i ∈ E.image (src o), node o d b E i x = 0 := by
    apply prod_eq_zero (mem_image_of_mem _ he)
    have ht : dst o e ∈ neighbours (src o) (dst o) E (src o e) :=
      mem_image_of_mem _ (mem_filter.mpr ⟨he,rfl⟩)
    exact expect_eq_zero fun z _ ↦ prod_eq_zero ht (by simp [response,not_lt.mpr hd])
  have bound (p : Endpoint m) (d : ℕ) (h : ∀ e ∈ E, (p e).val < d) :
      (E.image p).card ≤ d := by
    have ht : (E.image p).image Fin.val ⊆ range d := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (h e he)
    simpa only [card_image_of_injective _ Fin.val_injective,card_range] using card_le_card ht
  constructor
  · apply bound
    intro e he
    by_contra! h
    have hz (x : Cell m → X m) : ∏ j ∈ E.image Prod.snd, node (Network.col m) l true E j x = 0 :=
      pad (Network.col m) l true he h x
    exact hn (by simp [term,hz])
  apply bound
  intro e he
  by_contra! h
  have hz (x : Cell m → X m) : ∏ i ∈ E.image Prod.fst, node (Network.row m) k false E i x = 0 :=
    pad (Network.row m) k false he h x
  exact hn (by simp [term,hz])

theorem two_bands (hE : E.Nonempty) (hn : term l k E ≠ 0) :
    2 ≤ (E.image Prod.fst).card := by
  by_contra! h
  have hp := card_pos.mpr (hE.image Prod.fst)
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (E.image Prod.fst).card = 1 by omega)
  obtain ⟨e,he⟩ := hE
  have ht : neighbours Prod.snd Prod.fst E e.2 = {i} := by
    have hs : neighbours Prod.snd Prod.fst E e.2 ⊆ {i} :=
      hi ▸ image_mono Prod.fst (filter_subset (fun d ↦ d.2 = e.2) E)
    have hx : e.1 ∈ neighbours Prod.snd Prod.fst E e.2 :=
      mem_image_of_mem _ (mem_filter.mpr ⟨he,rfl⟩)
    exact Subset.antisymm hs (singleton_subset_iff.mpr ((mem_singleton.mp (hs hx)) ▸ hx))
  have hz (x : Cell m → X m) : ∏ j ∈ E.image Prod.snd, node (Network.col m) l true E j x = 0 := by
    apply prod_eq_zero (mem_image_of_mem _ he)
    change moments l true (neighbours Prod.snd Prod.fst E e.2) _ = 0
    rw [ht,moment_one]
  exact hn (by simp [term,hz])

theorem error (hm : 8 ≤ m) (hl : l ≤ m) (hk : k ≤ m) {D : ℝ}
    (hd : 0 ≤ D) (hlb : LineBound m l D) (hkb : LineBound m k D)
    (hx : (4/(m:ℝ))^2 * D * exp (exp 1 * D) ≤ 1/2) :
    |Whole.Q m l k - 1| ≤ 2 * ((4/(m:ℝ))^2 * D * exp (exp 1 * D))^2 := by
  let _ : NeZero m := ⟨by omega⟩
  have := words_nonempty m
  have h : term l k (∅ : Finset (Cell m)) = 1 := by simp [term]
  rw [expansion hl hk,← add_sum_erase _ _ (empty_mem_powerset _),h,add_sub_cancel_left]
  obtain ⟨w,hw,hwe⟩ := hkb
  obtain ⟨v,hv,hve⟩ := hlb
  rw [← sum_filter_ne_zero]
  exact (abs_sum_le_sum_abs _ _).trans (supported_sum (by omega) (sq_nonneg _) hd hd
    (fun _ _ hn ↦ hwe _ (support hn).2) (fun _ _ hn ↦ hve _ (support hn).1)
    (contraction hm (hw false) (hv true) _) 2
    (fun _ h ↦ two_bands (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_filter.mp h).1).1)
      (mem_filter.mp h).2) hx)

theorem dependence :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∀ l ≤ m, ∀ k ≤ m, |Whole.Q m l k - 1| ≤ C / (m:ℝ)^4 := by
  obtain ⟨D,hd,hD⟩ := line_bound
  let A := 16 * D * exp (exp 1 * D)
  have ht : Tendsto (fun m : ℕ ↦ A / (m:ℝ)^2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  refine ⟨2*A^2,?_⟩
  filter_upwards [eventually_ge_atTop 8,hD,ht.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with m hm hb hx l hl k hk
  have h : (4/(m:ℝ))^2 * D * exp (exp 1 * D) = A / (m:ℝ)^2 := by unfold A; ring
  apply (error hm hl hk hd (hb _ hl) (hb _ hk) (h.trans_le hx.le)).trans_eq
  rw [h]
  ring

end
end
end Sudoku.Whole
