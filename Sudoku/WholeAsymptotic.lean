module

public import Sudoku.WholeDependence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The labelled Sudoku asymptotic for an arbitrary rectangle of whole boxes -/

namespace Sudoku.Whole
public section
open Filter Topology Real
open scoped Classical
noncomputable section

/-- Probability of row validity in a single band of independently permuted boxes. -/
def probability (m j : ℕ) := (count m 1 j : ℝ) / ((m^2).factorial : ℝ)^j

theorem probability_eq (m j : ℕ) :
    probability m j = (Rect.T m j : ℝ) / (Fintype.card (X m) : ℝ)^j := by
  let e : {a : Grid m 1 j // Valid a} ≃ Rect.Bottom m j :=
    { toFun := fun a ↦ ⟨a.val 0,a.property.1 0⟩
      invFun := fun a ↦ ⟨fun _ ↦ a.val,fun _ ↦ a.property,
        fun _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
      left_inv := fun a ↦ Subtype.ext (funext fun i ↦ congrArg a.val (Subsingleton.elim 0 i))
      right_inv := fun _ ↦ rfl }
  have hc : count m 1 j = Rect.T m j * m.factorial ^ (m*j) :=
    (Fintype.card_congr e).trans (Rect.bottom_card m j)
  have hx : (Fintype.card (X m) : ℝ) * (m.factorial : ℝ)^m = (m^2).factorial := by
    exact_mod_cast card_words m
  rw [probability,hc,← hx,Nat.cast_mul,Nat.cast_pow,pow_mul,mul_pow]
  exact mul_div_mul_right _ _ (by positivity)

theorem exact_probabilities {m l k : ℕ} [NeZero m] (hl : l ≤ m) (hk : k ≤ m) :
    (count m l k : ℝ) = ((m^2).factorial : ℝ)^(l*k) *
      probability m k ^ l * probability m l ^ k * Q m l k := by
  rw [count_eq hl hk,prediction,probability_eq,probability_eq]

theorem mainTerm_eq (m l k : ℕ) :
    mainTerm m l k = ((m^2).factorial : ℝ)^(l*k) *
      (Rect.approx m k 0 / (((m^2).factorial : ℝ) / (m.factorial : ℝ)^m)^k)^l *
      (Rect.approx m l 0 / (((m^2).factorial : ℝ) / (m.factorial : ℝ)^m)^l)^k := by
  have hx : (Fintype.card (X m) : ℝ) = ((m^2).factorial : ℝ) / (m.factorial : ℝ)^m := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast card_words m
  rw [mainTerm,prediction,hx]

theorem ratio_exact {m l k : ℕ} [NeZero m] (hl : l ≤ m) (hk : k ≤ m)
    (u : ℕ → ℝ) (he : ∀ j ≤ m, (Rect.T m j : ℝ) = Rect.approx m j 0 * exp (u j)) :
    (count m l k : ℝ) / mainTerm m l k = exp (l * u k + k * u l) * Q m l k := by
  have hp (j : ℕ) (hj : j ≤ m) : Rect.approx m j 0 ≠ 0 :=
    left_ne_zero_of_mul ((he j hj).symm.trans_ne (Nat.cast_pos.mpr (Rect.T_pos hj)).ne')
  have hs : scale m ≠ 0 := by unfold scale; positivity
  have hpl := hp l hl
  have hpk := hp k hk
  rw [count_eq hl hk,mainTerm,prediction_eq,prediction_eq,he _ hk,he _ hl,exp_add,
    exp_nat_mul,exp_nat_mul,mul_pow,mul_pow]
  field_simp

theorem count_ratio (l k : ℕ → ℕ)
    (hl : ∀ᶠ m in atTop, l m ≤ m) (hk : ∀ᶠ m in atTop, k m ≤ m) :
    Tendsto (fun m ↦ (count m (l m) (k m) : ℝ) / mainTerm m (l m) (k m)) atTop (𝓝 1) := by
  obtain ⟨C,hc⟩ := dependence
  have ht : Tendsto (fun m : ℕ ↦ C / (m:ℝ)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hq : Tendsto (fun m ↦ Q m (l m) (k m)) atTop (𝓝 1) := by
    have hz : Tendsto (fun m ↦ Q m (l m) (k m) - 1) atTop (𝓝 0) := by
      apply Rect.smaller ht
      filter_upwards [hc,hl,hk] with m h a b
      exact (h _ a _ b).trans (le_abs_self _)
    simpa using hz.add_const 1
  obtain ⟨u,hu,hs⟩ := Rect.uniform_stack
  have small (a b : ℕ → ℕ) (ha : ∀ᶠ m in atTop, a m ≤ m) :
      Tendsto (fun m ↦ (a m : ℝ) * u m (b m) 0) atTop (𝓝 0) := by
    apply Rect.smaller (hu b (fun _ ↦ 0))
    filter_upwards [ha] with m h
    rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (abs_nonneg _)
  have he := (Real.continuous_exp.tendsto _).comp ((small l k hl).add (small k l hk))
  simp only [zero_add,exp_zero,Function.comp_def] at he
  have hprod := he.mul hq
  rw [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [hs,hl,hk,eventually_gt_atTop 0] with m h a b hm
  let _ : NeZero m := ⟨hm.ne'⟩
  exact (ratio_exact a b (fun j ↦ u m j 0) (fun j hj ↦ by
    rw [← Rect.U_zero]
    exact h _ _ ⟨hm,hj,Or.inl rfl⟩)).symm

/-- A single threshold works for every pair of side lengths, including empty sides. -/
theorem uniform_ratio {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ l ≤ m, ∀ k ≤ m, |(count m l k : ℝ) / mainTerm m l k - 1| < ε := by
  let err (m : ℕ) (p : ℕ × ℕ) := |(count m p.1 p.2 : ℝ) / mainTerm m p.1 p.2 - 1|
  let side (m : ℕ) := Finset.range (m+1)
  have mem (m l : ℕ) : l ∈ side m ↔ l ≤ m := Finset.mem_range.trans Nat.lt_succ_iff
  have worst (m : ℕ) := Finset.exists_max_image (side m ×ˢ side m) (err m)
    ⟨(0,0),Finset.mem_product.mpr ⟨(mem _ _).mpr (Nat.zero_le _),(mem _ _).mpr (Nat.zero_le _)⟩⟩
  choose p hp hmax using worst
  have h := count_ratio (fun m ↦ (p m).1) (fun m ↦ (p m).2)
    (Eventually.of_forall fun m ↦ (mem _ _).mp (Finset.mem_product.mp (hp m)).1)
    (Eventually.of_forall fun m ↦ (mem _ _).mp (Finset.mem_product.mp (hp m)).2)
  filter_upwards [(Metric.tendsto_nhds.mp h) ε hε] with m hm l hl k hk
  rw [Real.dist_eq] at hm
  exact lt_of_le_of_lt (hmax m (l,k)
    (Finset.mem_product.mpr ⟨(mem _ _).mpr hl,(mem _ _).mpr hk⟩)) hm

end
end
end Sudoku.Whole
