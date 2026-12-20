module

public import Sudoku.MarkedRow

/-! # Centring the marked-letter tests

A replacement in even one slot need not vanish for a fixed mask. Sum
over all sets of the given size containing the unreplaced positions
first. This sum is fixed by the pointwise stabilizer of the latter set.
-/

namespace Sudoku.Network
@[expose] public section
open Finset Matrix SymbolAction Equiv
open scoped Classical BigOperators
noncomputable section
variable {m t : ℕ}

def copies (S : Positions m) (y : X m) :=
  univ.filter fun x : X m ↦ ∀ i ∈ S, y.val i = x.val i

theorem copies_local (S : Positions m) {x y : X m} (h : ∀ i ∈ S, x.val i = y.val i) :
    copies S x = copies S y := by
  ext z
  simp only [copies,mem_filter]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [h i hi]

theorem copies_card (S : Positions m) (σ : Perm (Symbol m)) (x : X m) :
    (copies S (act σ x)).card = (copies (σ.finsetCongr S) x).card := by
  symm
  apply card_bijective _ (act σ).bijective
  intro y
  simp only [copies,mem_filter,mem_univ,true_and,finsetCongr_apply,forall_mem_map]
  rfl

abbrev Raw (m : ℕ) := Symbol m → Fin m

def test (q : Fin m → ℂ) (S : Positions m) (w : Raw m) (y : X m) : ℂ :=
  ∏ i ∈ S, ((if w i = y.val i then 1 else 0) - q (y.val i))

def replaced (a : ℂ) (q : Fin m → ℂ) (w : Raw m) (S T : Positions m) (y : X m) : ℝ :=
  (a * ((∏ i ∈ T, (if w i = y.val i then (1:ℂ) else 0)) *
    ∏ i ∈ S \ T, -q (y.val i))).re / (copies S y).card

theorem replaced_local (a : ℂ) (q : Fin m → ℂ) (w : Raw m) {S T : Positions m} (h : T ⊆ S) :
    project S *ᵥ replaced a q w S T = replaced a q w S T := by
  apply project_fixed
  intro x y he
  rw [replaced,replaced,copies_local S he]
  congr 4
  · exact prod_congr rfl fun i hi ↦ by rw [he i (h hi)]
  · exact prod_congr rfl fun i hi ↦ by rw [he i (mem_sdiff.mp hi).1]

theorem fixing_map {T : Positions m} {σ : Perm (Symbol m)} (h : σ ∈ fixing T) :
    σ.finsetCongr T = T := by
    ext i
    rw [finsetCongr_apply,mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      change σ j ∈ T
      rwa [mem_fixing.mp h j hj]
    exact fun hi ↦ ⟨i,hi,mem_fixing.mp h i hi⟩

theorem replaced_covariant (a : ℂ) (q : Fin m → ℂ) (w : Raw m) (S T : Positions m)
    {σ : Perm (Symbol m)} (h : σ ∈ fixing T) (y : X m) :
    replaced a q w S T (act σ y) = replaced a q w (σ.finsetCongr S) T y := by
  have ht := fixing_map h
  have hd : σ.finsetCongr S \ T = σ.finsetCongr (S \ T) := by
    simp only [finsetCongr_apply,map_sdiff] at ht ⊢
    rw [ht]
  rw [replaced,replaced,copies_card,hd,finsetCongr_apply σ (S \ T),prod_map]
  have he (i) (hi : i ∈ T) : (act σ y).val i = y.val i :=
    congrArg y.val (mem_fixing.mp h i hi)
  have hh : (∏ i ∈ T, if w i = (act σ y).val i then (1:ℂ) else 0) =
      ∏ i ∈ T, if w i = y.val i then (1:ℂ) else 0 :=
    prod_congr rfl fun i hi ↦ by rw [he i hi]
  rw [hh]
  rfl

theorem replacements_zero (a : ℂ) (q : Fin m → ℂ) (w : Raw m) (T : Positions m)
    (ht : t ≤ m^2) :
    ∑ S ∈ marks m t with T ⊂ S, marked S *ᵥ replaced a q w S T = 0 := by
  by_cases hh : T.card < t
  · have he (S : Positions m) (hs : S ∈ marks m t ∧ T ⊂ S) :
        marked S *ᵥ replaced a q w S T = layer m t *ᵥ replaced a q w S T := by
      rw [← marked_symm,marked,transpose_mul,layer_symm,project_symm,← mulVec_mulVec,
        replaced_local _ _ _ hs.2.1,mem_marks.mp hs.1]
    rw [sum_congr rfl (fun S h ↦ he S (mem_filter.mp h)),← mulVec_sum]
    apply layer_annihilates hh ht
    intro σ hσ x
    rw [Finset.sum_apply,Finset.sum_apply]
    apply sum_equiv σ.finsetCongr
    · intro S
      have ht' := fixing_map hσ
      rw [mem_filter,mem_filter,mem_marks,mem_marks]
      apply and_congr
      · simp
      · exact (show σ.finsetCongr T ⊂ σ.finsetCongr S ↔ T ⊂ S from
          map_ssubset_map).symm.trans (by rw [ht'])
    exact fun S _ ↦ replaced_covariant _ _ _ S T hσ x
  apply sum_eq_zero
  intro S h
  obtain ⟨hs,hT⟩ := mem_filter.mp h
  exact (hh ((card_lt_card hT).trans_eq (mem_marks.mp hs))).elim

theorem test_expansion (a : ℂ) (q : Fin m → ℂ) (w : Raw m) (S : Positions m) :
    (fun y ↦ (a * test q S w y).re / (copies S y).card) =
      ∑ T ∈ S.powerset, replaced a q w S T := by
  funext y
  simp only [test,sub_eq_add_neg,prod_add,mul_sum,Complex.re_sum,sum_div,
    Finset.sum_apply,replaced]

theorem centred_projection (a : ℂ) (q : Fin m → ℂ) (w : Raw m) (ht : t ≤ m^2) :
    ∑ S ∈ marks m t, marked S *ᵥ (fun y ↦ (a * test q S w y).re / (copies S y).card) =
      ∑ S ∈ marks m t, marked S *ᵥ replaced a q w S S := by
  have he (S : Positions m) : S.powerset.erase S =
      univ.filter (fun T ↦ T ⊂ S) := by
    ext T
    simp [ssubset_iff_subset_ne,and_comm]
  simp only [test_expansion,mulVec_sum]
  have split (S : Positions m) :
      ∑ T ∈ S.powerset, marked S *ᵥ replaced a q w S T =
      (∑ T : Positions m, if T ⊂ S then marked S *ᵥ replaced a q w S T else 0) +
        marked S *ᵥ replaced a q w S S := by
    rw [← sum_filter,← he,sum_erase_add _ _ (mem_powerset_self _)]
  simp only [split,sum_add_distrib]
  rw [sum_comm]
  simp only [← sum_filter,replacements_zero a q w _ ht,sum_const_zero,zero_add]

def sample (q : Fin m → ℂ) (S : Positions m) (w : Raw m) (x : X m) : ℂ :=
  ∑ y, test q S w y / (copies S y).card * component S y x

theorem component_matrix (S : Positions m) (v : X m → ℝ) :
    rootMatrix m *ᵥ marked S *ᵥ v = ∑ y, v y • component S y := by
  funext x
  rw [mulVec_mulVec,root_commutes,Finset.sum_apply]
  apply sum_congr rfl
  intro y _
  change (marked S * rootMatrix m) x y * v y = v y * component S y x
  rw [mul_comm,Matrix.mul_apply]
  exact congrArg (v y * ·) (sum_congr rfl fun j _ ↦
    congrArg (_ * ·) (congrArg (1 + ·) (polar_symm false j y)))

theorem sample_matrix (a : ℂ) (q : Fin m → ℂ) (w : Raw m) (S : Positions m) :
    (fun x ↦ (a * sample q S w x).re) =
      rootMatrix m *ᵥ marked S *ᵥ (fun y ↦ (a * test q S w y).re / (copies S y).card) := by
  rw [component_matrix]
  funext x
  simp only [sample,Finset.mul_sum,← mul_assoc,← mul_div_assoc,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  simp only [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.mul_re]

theorem unreplaced_matrix (a : ℂ) (q : Fin m → ℂ) (w : X m) (S : Positions m) :
    rootMatrix m *ᵥ marked S *ᵥ replaced a q w.val S S = a.re • component S w := by
  have hn : (copies S w).Nonempty := ⟨w,by simp [copies]⟩
  have hp : ((copies S w).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne'
  rw [component_matrix]
  calc
    _ = ∑ y, if y ∈ copies S w then (a.re / (copies S w).card) • component S w else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases he : ∀ i ∈ S, w.val i = y.val i
      · have hy : y ∈ copies S w := mem_filter.mpr ⟨mem_univ _,he⟩
        rw [ite_eq_left hy,component_local S he,copies_local S he]
        simp only [replaced,prod_boole,ite_eq_left he,sdiff_self,bot_eq_empty,prod_empty,mul_one]
      simp [replaced,prod_boole,he,copies]
    _ = _ := by
      rw [sum_ite_mem,univ_inter,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
        mul_div_cancel₀ _ hp]

theorem sample_zero (S : Positions m) (w x : X m) :
    sample 0 S w.val x = component S w x := by
  have he (a : ℂ) : (a * sample 0 S w.val x).re = a.re * component S w x := by
    have hu := unreplaced_matrix a 0 w S
    have hv := sample_matrix a 0 w.val S
    unfold replaced at hu
    simp only [sdiff_self,bot_eq_empty,prod_empty,mul_one] at hu
    simp only [test,Pi.zero_apply,sub_zero] at hv
    exact congrFun (hv.trans hu) x
  apply Complex.ext
  · simpa using he 1
  simpa using he Complex.I

theorem sample_sum (a : ℂ) (q : Fin m → ℂ) (w : Raw m) (ht : t ≤ m^2) :
    ∑ S ∈ marks m t, (fun x ↦ (a * sample q S w x).re) =
      ∑ S ∈ marks m t, (fun x ↦ (a * sample 0 S w x).re) := by
  simp only [sample_matrix,← mulVec_sum,centred_projection a _ w ht]
  unfold replaced
  simp only [sdiff_self,bot_eq_empty,prod_empty]

theorem sample_project (a : ℂ) (q : Fin m → ℂ) (w : Raw m) (S : Positions m) :
    project S *ᵥ (fun x ↦ (a * sample q S w x).re) = (fun x ↦ (a * sample q S w x).re) := by
  rw [sample_matrix,mulVec_mulVec _ (rootMatrix m),root_commutes,mulVec_mulVec,← Matrix.mul_assoc,
    marked,← Matrix.mul_assoc,project_nested (Subset.refl S)]

theorem sample_pair_re (a : ℂ) (q : Fin m → ℂ) (u : X m) (w : Raw m) (ht : t ≤ m^2) :
    ∑ S ∈ marks m t, component S u ⬝ᵥ (fun x ↦ (a * sample q S w x).re) =
      ∑ S ∈ marks m t, component S u ⬝ᵥ (fun x ↦ (a * sample 0 S w x).re) := by
  let v := layer m t *ᵥ (fun x ↦ 1 + polar m false u x)
  have he (S : Positions m) (h : S ∈ marks m t) (f : X m → ℝ) (hf : project S *ᵥ f = f) :
      component S u ⬝ᵥ f = v ⬝ᵥ f := by
    rw [component,marked,mem_marks.mp h,← mulVec_mulVec,← project_symm S,
      mulVec_transpose,← dotProduct_mulVec,hf]
  calc
    _ = v ⬝ᵥ (∑ S ∈ marks m t, (fun x ↦ (a * sample q S w x).re)) := by
      rw [dotProduct_sum]
      exact sum_congr rfl fun S h ↦ he S h _ (sample_project _ _ _ _)
    _ = _ := by
      rw [sample_sum a q w ht,dotProduct_sum]
      symm
      exact sum_congr rfl fun S h ↦ he S h _ (sample_project _ _ _ _)

theorem sample_pair (q : Fin m → ℂ) (u : X m) (w : Raw m) (ht : t ≤ m^2) :
    ∑ S ∈ marks m t, ∑ x, (component S u x : ℂ) * sample q S w x =
      ∑ S ∈ marks m t, ∑ x, (component S u x : ℂ) * sample 0 S w x := by
  have he (a : ℂ) :
      (a * ∑ S ∈ marks m t, ∑ x, (component S u x : ℂ) * sample q S w x).re =
      (a * ∑ S ∈ marks m t, ∑ x, (component S u x : ℂ) * sample 0 S w x).re := by
    simp only [Finset.mul_sum,mul_left_comm a (↑(_ : ℝ) : ℂ),Complex.re_sum,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    simpa only [dotProduct,Complex.mul_re] using
      sample_pair_re a q u w ht
  apply Complex.ext
  · simpa using he 1
  simpa using he Complex.I

theorem sample_pair_all (q : Fin m → ℂ) (u : X m) (w : Raw m) :
    ∑ S : Positions m, ∑ x, (component S u x : ℂ) * sample q S w x =
      ∑ S : Positions m, ∑ x, (component S u x : ℂ) * sample 0 S w x := by
  have hu : (univ : Finset (Positions m)) = (univ : Positions m).powerset := by ext; simp
  rw [hu,sum_powerset,sum_powerset,card_univ,show Fintype.card (Symbol m) = m^2 from
    Fintype.card_fin _]
  exact sum_congr rfl fun i hi ↦ sample_pair q u w (Nat.le_of_lt_succ (mem_range.mp hi))

end
end
end Sudoku.Network
