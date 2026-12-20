module

public import Sudoku.RectangleMarginals
public import Sudoku.RectangleEndpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Two scalar estimates on one placement suffice for interior rectangles -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Network SymbolAction Finset Filter Topology
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ}

def stackTensor (f : Placement m h) (L : Fin k → Feature m (X m)) (x : Fin k → X m) :=
  𝔼 z : ColumnSample m k h, sampleDensity f z * ∏ i, L i (z.2 i) (x i)

def stackRoot (m k : ℕ) := fun (_ : Fin k) (w j : X m) ↦ 1 + polar m false w j

theorem marginal_empty (hf : Feasible m k h) (f : Placement m h) :
    rms (marginal f (∅ : Finset (Fin k))) = 1 := by
  have := words_nonempty m
  simp [marginal,rms,sample_mean hf]

theorem stack_spectrum (hf : Feasible m k h) (f : Placement m h) :
    rms (stackTensor f (stackRoot m k))^2 = 1 + Sudoku.energy (profile k f) k := by
  have hg (i : Fin k) (z w : ColumnSample m k h) :
      (𝔼 t, stackRoot m k i (z.2 i) t * stackRoot m k i (w.2 i) t) =
        1 + absolute m (z.2 i) (w.2 i) := fullRoot_gram (i.castLE hf.2.1) _ _
  have he (S : Finset (Fin k)) :
      rms (marginal f S)^2 = (if S = ∅ then 1 else 0) + profile k f S.card ^ 2 := by
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [marginal_empty hf,profile_zero]
    rw [ite_eq_right hs.ne_empty,zero_add,profile_eq _ _ hs]
  unfold stackTensor
  rw [weighted_gram (sampleDensity f) univ
    (fun i (z : ColumnSample m k h) ↦ stackRoot m k i (z.2 i))]
  simp only [hg,prod_one_add,mul_sum,expect_sum_comm,← marginal_gram,he,sum_add_distrib,
    sum_ite_eq',empty_mem_powerset,ite_true,sum_powerset_apply_card (fun d ↦ profile k f d ^ 2),
    card_univ,Fintype.card_fin,nsmul_eq_mul,Sudoku.energy]

def SpectrumBound (k : ℕ) (f : Placement m h) (D : ℝ) :=
  (∀ i : Fin k, rms (marginal f {i})^2 ≤ (D / m)^2) ∧
    rms (stackTensor f (stackRoot m k))^2 ≤ 1 + ((k:ℝ)/m * D)^2

theorem local_spectrum (hf : Feasible m k h) (hk : 0 < k) (f : Placement m h)
    {D : ℝ} (he : SpectrumBound k f D) : LocalEnergy m k h (2*D) := by
  have hm := Nat.zero_lt_of_lt hf.1
  have h1 : profile k f 1 ^ 2 ≤ (↑k / (m:ℝ) * D / k)^2 := by
    have ht := he.1 ⟨0,hk⟩
    rw [← profile_eq f f (singleton_nonempty _),card_singleton] at ht
    rwa [show ↑k / (m:ℝ) * D / k = D/m by field_simp]
  have ht := he.2
  rw [stack_spectrum hf,add_le_add_iff_left] at ht
  refine ⟨profile k f,profile_bounds hf.2.1 f,fun a ha ↦ ?_⟩
  apply (restricted_stack hk (profile_zero k f) h1 ht a ha).trans_eq
  congr 1
  field_simp

def InteriorSpectrum : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m in atTop, ∀ k h, 0 < k → k+1 < m → (hh : h < m) →
    SpectrumBound k (⟨forbidden hh.le,forbidden_inj hh.le⟩ : Placement m h) D

theorem dependence_of_spectrum (he : InteriorSpectrum) : DependenceEstimate := by
  obtain ⟨D,hd,hv⟩ := he
  obtain ⟨B,hb,hbnd⟩ := boundary_uniform
  obtain ⟨C,hc⟩ := active_Q B hb
  obtain ⟨R,hr⟩ := active_Q (2*D) (by positivity)
  intro k h hf
  have ht : Tendsto (fun m : ℕ ↦ max C R / (m:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hz : Tendsto (fun m ↦ Q m (k m) (h m) - 1) atTop (𝓝 0) := by
    apply smaller ht
    filter_upwards [hc,hr,hbnd,hv,hf] with m hc hr hs hv hf
    apply le_trans _ (le_abs_self _)
    by_cases he : Boundary m (k m)
    · exact (hc _ _ hf (hs _ _ hf he)).trans (div_le_div_of_nonneg_right
        (le_max_left _ _) (sq_nonneg _))
    unfold Boundary at he
    have hk : 0 < k m := by omega
    exact (hr _ _ hf (local_spectrum hf hk _ (hv _ _ hk (by omega) hf.1))).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  simpa using hz.add_const 1

theorem statement_of_spectrum (he : InteriorSpectrum) : Statement :=
  statement_of_dependence (dependence_of_spectrum he)

theorem complete_singleton (f : Placement m 0) (i : Fin k) : marginal f {i} = 0 := by
  have := words_nonempty m
  let F (t : X m) := 𝔼 z : ColumnSample m k 0, sampleDensity f z * polar m false (z.2 i) t
  have hc (x y : X m) : F x = F y := by
    obtain ⟨σ,rfl⟩ := relabel_transitive x y
    apply Fintype.expect_equiv (samplePerm σ (Equiv.refl _))
    intro z
    rw [perm_density (f := f) (fun p ↦ Fin.elim0 p.1)]
    exact congrArg (sampleDensity f z * ·) ((polar_feature m false).symbols σ _ _).symm
  have hz : (𝔼 t, F t) = 0 := by
    unfold F
    rw [expect_comm]
    have he (w : X m) : (𝔼 j, polar m false w j) = 0 := by
      rw [expect_univ,(polar_feature m false).centred,smul_zero]
    simp [← mul_expect,he]
  funext x
  simpa only [marginal,prod_singleton,Pi.zero_apply] using
    ((Fintype.expect_const (F (x i))).symm.trans
      ((expect_congr rfl (fun t _ ↦ hc (x i) t)).trans hz))

theorem one_band_energy (hm : 0 < m) (D : ℝ) : LocalEnergy m 1 0 D := by
  let f : Placement m 0 := ⟨forbidden (Nat.zero_le _),forbidden_inj _⟩
  have he : profile 1 f 1 = 0 := by
    have ht := profile_eq f f (singleton_nonempty (0 : Fin 1))
    simpa [complete_singleton,rms] using ht
  refine ⟨profile 1 f,profile_bounds hm f,fun a ha ↦ ?_⟩
  interval_cases a <;> simp [Sudoku.energy,sum_range_succ,profile_zero,he]
  positivity

theorem edge_heights (H : ℕ → ℕ) (hf : ∀ᶠ m in atTop, H m ≤ m^2)
    (hb : ∀ᶠ m in atTop, H m ≤ m ∨ m^2 ≤ H m + m) :
    Tendsto (fun m ↦ (heightCount m (H m) : ℝ) / heightMain m (H m)) atTop (𝓝 1) := by
  obtain ⟨D,hd,hv⟩ := boundary_uniform
  have hh : ∀ᶠ m in atTop, Feasible m (H m / m) (H m % m) := by
    filter_upwards [hf,eventually_ge_atTop 1] with m he hm
    exact feasible_height hm he
  apply ratio_of_local _ _ hh hd
  filter_upwards [hv,hh,hb,eventually_ge_atTop 1] with m he hfm hbm hm
  by_cases h : H m = m
  · rw [h,Nat.div_self hm,Nat.mod_self]
    exact one_band_energy hm D
  apply he _ _ hfm
  rcases hbm with hl|hr
  · exact Or.inl (Nat.div_eq_of_lt (hl.lt_of_ne h))
  have ht : m-1 ≤ H m / m := by
    rw [Nat.le_div_iff_mul_le hm,Nat.sub_mul,one_mul,← sq]
    omega
  exact Or.inr (by omega)

end
end
end Sudoku.Rect.Stack
