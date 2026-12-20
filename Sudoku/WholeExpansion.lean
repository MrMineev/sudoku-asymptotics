module

public import Sudoku.WholeLines

/-! # Expand the two-sided count on the ambient square of box indices -/

namespace Sudoku.Whole
@[expose] public section
open Network Finset
open scoped Classical BigOperators
noncomputable section
variable {m l k : ℕ}

abbrev Padded (m l k : ℕ) := Lines m m k × Lines m m l

def factor (p : Padded m l k) (e : Cell m) : ℝ :=
  𝔼 t, response false e.2 (p.1 e.1) t * response true e.1 (p.2 e.2) t

theorem front_mean {Z : Type} [Fintype Z] [Nonempty Z] (hk : k ≤ m) (F : (Fin k → Z) → ℝ) :
    (𝔼 s : Fin m → Z, F (s ∘ Fin.castLE hk)) = 𝔼 s, F s := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin m ↦ i.val < k) (fun _ ↦ Z)
  apply (Fintype.expect_equiv e _ (fun y ↦ F (y.1 ∘ Rect.initialRows hk)) (fun _ ↦ rfl)).trans
  rw [← univ_product_univ,expect_product]
  simp only [expect_const,univ_nonempty]
  exact Fintype.expect_equiv ((Rect.initialRows hk).symm.arrowCongr (Equiv.refl _)) _ _
    fun _ ↦ rfl

theorem front_prod (hk : k ≤ m) (f : Fin m → ℝ) (hf : ∀ i, k ≤ i.val → f i = 1) :
    ∏ i, f i = ∏ i, f (Fin.castLE hk i) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin m ↦ i.val < k),
    prod_eq_one (f := fun i : {i : Fin m // ¬ i.val < k} ↦ f i.val)
      (fun i _ ↦ hf _ (not_lt.mp i.property)),mul_one]
  exact (Fintype.prod_equiv (Rect.initialRows hk) _ _ fun _ ↦ rfl).symm

theorem factor_prod (hl : l ≤ m) (hk : k ≤ m) (p : Padded m l k) :
    (∏ e, (1 + factor p e)) =
      ∏ i : Fin l, ∏ j : Fin k,
        (1 + centred ((p.1 (i.castLE hl)).val j) ((p.2 (j.castLE hk)).val i)) := by
  rw [← univ_product_univ,prod_product,front_prod hl _ (by
    intro i hi
    exact prod_eq_one fun j _ ↦ by simp [factor,response,not_lt.mpr hi])]
  apply prod_congr rfl
  intro i _
  rw [front_prod hk _ (by intro j hj; simp [factor,response,not_lt.mpr hj])]
  apply prod_congr rfl
  intro j _
  rw [polar_factors m]
  simp [factor,response,i.isLt,j.isLt]

theorem Q_padded [NeZero m] (hl : l ≤ m) (hk : k ≤ m) :
    Q m l k = 𝔼 p : Padded m l k, ∏ e, (1 + factor p e) := by
  let _ : Nonempty (Rect.Lists m k) := Fintype.card_pos_iff.mp (Rect.T_pos hk)
  let _ : Nonempty (Rect.Lists m l) := Fintype.card_pos_iff.mp (Rect.T_pos hl)
  let F (s : Lines m l k) (t : Lines m k l) :=
    ∏ i, ∏ j, (1 + centred ((s i).val j) ((t j).val i))
  simp only [Q,factor_prod hl hk]
  rw [← univ_product_univ,expect_product,← univ_product_univ,expect_product]
  symm
  refine Eq.trans ?_ (front_mean hl (fun s ↦ 𝔼 t, F s t))
  exact expect_congr rfl fun s _ ↦ front_mean hk (F (s ∘ Fin.castLE hl))

def node (o : Orientation m) (k : ℕ) (b : Bool) (E : Finset (Cell m)) (i : Fin m) :
    Tensor (Cell m) (X m) :=
  fun x ↦ moments k b (neighbours (src o) (dst o) E i) (Network.line o i x)

def term (l k : ℕ) (E : Finset (Cell m)) :=
  𝔼 x, (∏ i ∈ E.image Prod.fst, node (Network.row m) k false E i x) *
    ∏ j ∈ E.image Prod.snd, node (Network.col m) l true E j x

theorem line_product [NeZero m] (o : Orientation m) (hk : k ≤ m) (b : Bool)
    (E : Finset (Cell m)) (x : Cell m → X m) :
    (𝔼 s : Lines m m k, ∏ e ∈ E, response b (dst o e) (s (src o e)) (x e)) =
      ∏ i ∈ E.image (src o), node o k b E i x := by
  let _ : Nonempty (Rect.Lists m k) := Fintype.card_pos_iff.mp (Rect.T_pos hk)
  let F (i : Fin m) (z : Rect.Lists m k) :=
    ∏ e ∈ E with src o e = i, response b (dst o e) z (x e)
  calc
    _ = 𝔼 s : Lines m m k, ∏ i ∈ E.image (src o), F i (s i) := by
      apply expect_congr rfl
      intro s _
      rw [← prod_fiberwise_of_maps_to (s := E) (g := src o) (t := E.image (src o))
        (fun _ h ↦ mem_image_of_mem _ h)]
      apply prod_congr rfl
      intro i _
      exact prod_congr rfl fun e h ↦ by rw [(mem_filter.mp h).2]
    _ = _ := by
      rw [← prod_mean_on _ F]
      refine prod_congr rfl fun i _ ↦ expect_congr rfl fun z _ ↦ ?_
      unfold neighbours
      rw [prod_image]
      · apply prod_congr rfl
        intro e h
        rw [Network.line,← (mem_filter.mp h).2]
        exact congrArg (response b _ z) (congrArg x (o.symm_apply_apply e).symm)
      · intro e he d hd h
        exact o.injective (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) h)

theorem expansion [NeZero m] (hl : l ≤ m) (hk : k ≤ m) :
    Q m l k = ∑ E ∈ (univ : Finset (Cell m)).powerset, term l k E := by
  have := words_nonempty m
  rw [Q_padded hl hk]
  simp only [prod_one_add,expect_sum_comm]
  apply sum_congr rfl
  intro E _
  have he (p : Padded m l k) : ∏ e ∈ E, factor p e =
      𝔼 x : Cell m → X m, ∏ e ∈ E,
        response false e.2 (p.1 e.1) (x e) * response true e.1 (p.2 e.2) (x e) :=
    prod_mean_on E (fun e t ↦ response false e.2 (p.1 e.1) t * response true e.1 (p.2 e.2) t)
  simp_rw [he,prod_mul_distrib]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [← univ_product_univ,expect_product]
  exact (Fintype.expect_mul_expect
    (fun s : Lines m m k ↦ ∏ e ∈ E, response false e.2 (s e.1) (x e))
    (fun t : Lines m m l ↦ ∏ e ∈ E, response true e.1 (t e.2) (x e))).symm.trans
    (congrArg₂ (· * ·) (line_product (Network.row m) hk false E x)
      (line_product (Network.col m) hl true E x))

end
end
end Sudoku.Whole
