module

public import Sudoku.RectangleOrders
public import Sudoku.RectangleExpansion
public import Sudoku.RectangleReduction

/-! # The rectangle dependence factor as an average of one-sided networks -/

namespace Sudoku.Rect
@[expose] public section
open Finset Network Filter Topology
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ}

def initialRows (hk : k ≤ m) : Fin k ≃ {i : Fin m // i.val < k} where
  toFun i := ⟨i.castLE hk,i.isLt⟩
  invFun i := ⟨i.val.val,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem initial_mean [NeZero m] (hk : k ≤ m) (F : (Fin k → Skeleton m) → ℝ) :
    (𝔼 s : Side m, F (s ∘ Fin.castLE hk)) = 𝔼 s, F s := by
  let _ : Nonempty (Skeleton m) := Fintype.card_pos_iff.mp (skeleton_pos m)
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin m ↦ i.val < k) (fun _ ↦ Skeleton m)
  apply (Fintype.expect_equiv e _ (fun y ↦ F (y.1 ∘ initialRows hk)) (fun _ ↦ rfl)).trans
  rw [← univ_product_univ,expect_product]
  simp only [expect_const,univ_nonempty]
  exact Fintype.expect_equiv ((initialRows hk).symm.arrowCongr (Equiv.refl _)) _ _ fun _ ↦ rfl

def stackResponse (i : Fin m) (z : ColumnSample m k h) (t : X m) :=
  if hi : i.val < k then polar m true (z.2 ⟨i.val,hi⟩) t else 0

def stackMoments (k : ℕ) (f : Placement m h) : Moments m :=
  responses (stackResponse (k := k)) (sampleDensity f)

theorem response_prod (hk : k ≤ m) (s : Side m) (j : Fin m) (z : ColumnSample m k h) :
    (∏ i, (1 + interact stackResponse i ((s i).val j) z)) =
      testColumn (s ∘ Fin.castLE hk) j z.2 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin m ↦ i.val < k)]
  have he : (∏ i : {i : Fin m // ¬ i.val < k},
      (1 + interact stackResponse i.val ((s i.val).val j) z)) = 1 :=
    prod_eq_one fun i _ ↦ by simp [interact,stackResponse,i.property]
  rw [he,mul_one]
  symm
  apply Fintype.prod_equiv (initialRows hk)
  intro i
  rw [polar_factors m]
  simp [interact,stackResponse,initialRows,i.isLt]

theorem score_network (hf : Feasible m k h) (b : Bottom m h) :
    averagedScore k b = networkSum (stackMoments k ∘ placement b) := by
  let _ : NeZero m := ⟨(Nat.zero_lt_of_lt hf.1).ne'⟩
  refine Eq.trans ?_ (expand_network stackResponse (fun j ↦ sampleDensity (placement b j))
    (fun j ↦ sample_mean hf _))
  simp_rw [response_prod hf.2.1]
  exact (initial_mean hf.2.1 (fun s ↦ ∏ j, 𝔼 z,
    sampleDensity (placement b j) z * testColumn s j z.2)).symm

theorem Q_network (hf : Feasible m k h) :
    Q m k h = 𝔼 b : Bottom m h, networkSum (stackMoments k ∘ placement b) := by
  let _ : NeZero m := ⟨(Nat.zero_lt_of_lt hf.1).ne'⟩
  exact (Q_average m k h).trans (expect_congr rfl fun b _ ↦ score_network hf b)

def StackEnergy : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m in atTop, ∀ k h, Feasible m k h →
    ∃ v : ℕ → ℝ, (∀ f : Placement m h, StackBounds (stackMoments k f) v) ∧
      v 0 = 0 ∧ v 1 ^ 2 ≤ (D / m)^2 ∧ energy v m ≤ D^2

theorem Q_bound (hf : Feasible m k h) {r : ℝ}
    (hn : ∀ b : Bottom m h, |networkSum (stackMoments k ∘ placement b) - 1| ≤ r) :
    |Q m k h - 1| ≤ r := by
  let _ : NeZero m := ⟨(Nat.zero_lt_of_lt hf.1).ne'⟩
  have hb : Nonempty (Bottom m h) := Fintype.card_pos_iff.mp (by
    rw [bottom_card]
    exact Nat.mul_pos (T_pos hf.1.le) (pow_pos (Nat.factorial_pos _) _))
  rw [Q_network hf,← expect_const (univ_nonempty (α := Bottom m h)) (1:ℝ),
    ← expect_sub_distrib]
  exact (abs_mean_le _).trans (expect_le univ_nonempty fun b _ ↦ hn b)

theorem uniform_Q (he : StackEnergy) :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∀ k h, Feasible m k h → |Q m k h - 1| ≤ C / (m:ℝ)^2 := by
  obtain ⟨D,hd,hv⟩ := he
  obtain ⟨C,hc⟩ := network_uniform (2*D) (by positivity)
  refine ⟨C,?_⟩
  filter_upwards [hv,hc] with m hw hn k h hf
  obtain ⟨v,hbnd,h0,h1,hen⟩ := hw k h hf
  exact Q_bound hf fun b ↦ hn _ v (fun j ↦ hbnd _) (fun E _ _ ↦
    restricted_stack (Nat.zero_lt_of_lt hf.1) h0 h1 hen _
      (by simpa using card_le_univ (E.image Prod.fst)))

theorem dependence_of_energy (he : StackEnergy) : DependenceEstimate := by
  obtain ⟨C,hc⟩ := uniform_Q he
  intro k h hf
  have ht : Tendsto (fun m : ℕ ↦ C / (m:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hz : Tendsto (fun m ↦ Q m (k m) (h m) - 1) atTop (𝓝 0) := by
    apply smaller ht
    filter_upwards [hc,hf] with m hb hm
    exact (hb _ _ hm).trans (le_abs_self _)
  simpa using hz.add_const 1

end
end
end Sudoku.Rect
