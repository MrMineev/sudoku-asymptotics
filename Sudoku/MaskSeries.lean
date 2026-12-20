module

public import Sudoku.MaskCount

/-! # Two scalar series for weighted sums over masks -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m A : ℕ} {f g : ℕ → ℝ} {u v : ℝ}

def level (m A : ℕ) := univ.filter fun p : Mask m ↦ markCount p = A

def margins (p : Mask m) := (fun i ↦ (p i).card, fun s ↦ (active p s).card)

def weight (f g : ℕ → ℝ) (p : Mask m) :=
  (∏ i, f (p i).card) * ∏ s, g (active p s).card

def term (f : ℕ → ℝ) (u : ℝ) (n : ℕ) := f n * u^n / n.factorial

def series (n : ℕ) (f : ℕ → ℝ) (u : ℝ) := ∑ j ∈ range (n+1), term f u j

theorem term_nn (hf : ∀ n, 0 ≤ f n) (hu : 0 ≤ u) (n : ℕ) : 0 ≤ term f u n :=
  div_nonneg (mul_nonneg (hf n) (pow_nonneg hu _)) (Nat.cast_nonneg _)

theorem term_product {α : Type} [Fintype α] (t : α → ℕ) (ht : ∑ i, t i = A) :
    ∏ i, term f u (t i) = (∏ i, f (t i)) * u^A / facts t := by
  simp only [term,prod_div_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,ht,facts,Nat.cast_prod]

def Allocation (S : Finset (Mask m)) (A : ℕ) (D : ℝ) :=
  ∀ (P : Finset (Mask m)) t k, P ⊆ S → P ⊆ family t k → ∑ i, t i = A → ∑ s, k s = A →
    D * P.card * facts t * facts k ≤ A.factorial

theorem level_allocation (m A : ℕ) : Allocation (level m A) A 1 := by
  intro P t k _ h ht hk
  rw [one_mul]
  exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card h))).trans
    (family_bound ht hk)

theorem allocation_fibre (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {S : Finset (Mask m)} {D : ℝ} (hs : S ⊆ level m A) (hd : Allocation S A D)
    (t : Fin m → ℕ) (k : Symbol m → ℕ) :
    (u*v)^A * (D * ∑ p ∈ S with margins p = (t,k), weight f g p) ≤
      A.factorial * ((∏ i, term f u (t i)) * ∏ s, term g v (k s)) := by
  let P := S.filter fun p ↦ margins p = (t,k)
  change _ * (D * ∑ p ∈ P, weight f g p) ≤ _
  have he (p : Mask m) (hp : p ∈ P) : p ∈ family t k := by
    have h := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa [margins,funext_iff] using h⟩
  obtain h | ⟨p,hp⟩ := eq_empty_or_nonempty P
  · rw [h,sum_empty,mul_zero,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (prod_nonneg fun _ _ ↦ term_nn hf hu _) (prod_nonneg fun _ _ ↦ term_nn hg hv _))
  obtain ⟨hr,hc⟩ := (mem_filter.mp (he p hp)).2
  have ha := (mem_filter.mp (hs (mem_filter.mp hp).1)).2
  have ht : ∑ i, t i = A := (sum_congr rfl fun i _ ↦ (hr i).symm).trans ha
  have hk : ∑ s, k s = A := (sum_congr rfl fun s _ ↦ (hc s).symm).trans ((sum_active p).trans ha)
  have hw : ∑ p ∈ P, weight f g p = ∑ _p ∈ P, (∏ i, f (t i)) * ∏ s, g (k s) := by
    apply sum_congr rfl
    intro q hq
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp (he q hq)).2
    simp only [weight,h₁,h₂]
  have hb := hd P t k (filter_subset ..) (fun _ hq ↦ he _ hq) ht hk
  have hpos {α : Type} [Fintype α] (a : α → ℕ) : (0 : ℝ) < facts a := by
    rw [facts,Nat.cast_prod]
    exact prod_pos fun _ _ ↦ by positivity
  rw [hw,sum_const,nsmul_eq_mul,term_product t ht,term_product k hk,div_mul_div_comm,
    ← mul_div_assoc,le_div_iff₀ (mul_pos (hpos t) (hpos k)),mul_pow]
  have hn : 0 ≤ ((∏ i, f (t i)) * u^A) * ((∏ s, g (k s)) * v^A) :=
    mul_nonneg (mul_nonneg (prod_nonneg fun _ _ ↦ hf _) (pow_nonneg hu _))
      (mul_nonneg (prod_nonneg fun _ _ ↦ hg _) (pow_nonneg hv _))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hb hn)

theorem fibre_bound (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (A : ℕ) (t : Fin m → ℕ) (k : Symbol m → ℕ) :
    (u*v)^A * (∑ p ∈ level m A with margins p = (t,k), weight f g p) ≤
      A.factorial * ((∏ i, term f u (t i)) * ∏ s, term g v (k s)) := by
  simpa only [one_mul] using allocation_fibre hf hg hu hv (Subset.refl _) (level_allocation m A) t k

theorem allocation_series (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {S : Finset (Mask m)} {D : ℝ} (hs : S ⊆ level m A) (hd : Allocation S A D) :
    (u*v)^A * (D * ∑ p ∈ S, weight f g p) ≤
      A.factorial * (series (m^2) f u ^ m * series m g v ^ (m^2)) := by
  let R := Fintype.piFinset fun _ : Fin m ↦ range (m^2+1)
  let C := Fintype.piFinset fun _ : Symbol m ↦ range (m+1)
  have he (p) (_ : p ∈ S) : margins p ∈ R ×ˢ C := by
    apply mem_product.mpr
    constructor
    · exact Fintype.mem_piFinset.mpr fun i ↦
        mem_range.mpr (Nat.lt_succ_of_le (SymbolAction.positions_le _))
    · exact Fintype.mem_piFinset.mpr fun s ↦ mem_range.mpr
        (Nat.lt_succ_of_le (by simpa [margins] using card_le_univ (active p s)))
  rw [← sum_fiberwise_of_maps_to he,series,series,sum_pow',sum_pow',sum_product,mul_sum,sum_mul,
    mul_sum,mul_sum]
  apply sum_le_sum
  intro t _
  rw [mul_sum,mul_sum,mul_sum,mul_sum]
  exact sum_le_sum fun k _ ↦ allocation_fibre hf hg hu hv hs hd t k

theorem series_bound (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (m A : ℕ) :
    (u*v)^A * ∑ p ∈ level m A, weight f g p ≤
      A.factorial * (series (m^2) f u ^ m * series m g v ^ (m^2)) := by
  simpa only [one_mul] using allocation_series hf hg hu hv (Subset.refl _) (level_allocation m A)

end
end
end Sudoku.Network.Masking
