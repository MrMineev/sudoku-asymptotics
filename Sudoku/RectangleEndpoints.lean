module

public import Sudoku.RectangleActive
public import Sudoku.RectangleBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Unconditional rectangle limits in the first and last bands -/

namespace Sudoku.Rect
@[expose] public section
open Finset Network Filter Topology
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ}

theorem full_moment (f : Placement m 0) (S : Finset (Fin m)) :
    stackMoments m f S = moment (polar m true) S := by
  have := words_nonempty m
  have ha (π : BoxOrder m 0) (y : Fin m → X m) :
      Admissible (permuted f π) y ↔ IsSkeleton y :=
    ⟨And.left,fun hy ↦ ⟨hy,fun _ p ↦ Fin.elim0 p.1⟩⟩
  funext x
  let G (y : Fin m → X m) := ∏ i ∈ S, polar m true (y i) (x i)
  have he (π : BoxOrder m 0) :
      (𝔼 y : Fin m → X m, stackDensity (permuted f π) y * G y) =
        𝔼 s : Skeleton m, G s.val := by
    simp only [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
      stackDensity,ha,ite_mul,zero_mul,← sum_filter,← mul_sum,scale,U_zero,T_full,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,NNRat.cast_pow]
    rw [sum_subtype _ (fun _ ↦ mem_filter.trans (and_iff_right (mem_univ _)))]
    unfold skeletonCount
    rw [inv_div,div_mul_eq_mul_div,← mul_div_assoc,← mul_assoc,inv_mul_cancel₀
      (by positivity),one_mul,div_eq_inv_mul]
  unfold stackMoments responses
  rw [← univ_product_univ,expect_product]
  refine (expect_congr rfl (fun π _ ↦ Eq.trans ?_ (he π))).trans (Fintype.expect_const _)
  exact expect_congr rfl fun y _ ↦ congrArg (stackDensity (permuted f π) y * ·)
    (prod_congr rfl fun i _ ↦ by rw [stackResponse,dite_eq_left i.isLt])

def Boundary (m k : ℕ) := k = 0 ∨ m ≤ k+1

theorem boundary_energy (hf : Feasible m k h) (hb : Boundary m k)
    {D : ℝ} (hd : 0 ≤ D) (hw : W m ≤ D^2) : LocalEnergy m k h (2*D) := by
  have hm := Nat.zero_lt_of_lt hf.1
  let _ : NeZero m := ⟨hm.ne'⟩
  rcases hb with rfl | hb
  · refine ⟨fun _ ↦ 0,fun f S hs ↦ ?_,fun a _ ↦ ?_⟩
    · obtain ⟨i,hi⟩ := hs
      rw [unused_zero hi (Nat.zero_le _)]
      simp [rms]
    · simp [Sudoku.energy]
      positivity
  rcases hf.2.1.eq_or_lt with rfl | hl
  · have hh := hf.2.2.resolve_right (lt_irrefl _)
    subst h
    refine ⟨Network.weight k,fun f S hs ↦ by rw [full_moment,polar_rms true S hs],?_⟩
    rw [W_eq_energy] at hw
    exact restricted_band hm (weight_zero _) (hw.trans (by nlinarith))
  have he : k+1 = m := by omega
  subst m
  exact forced_energy hf.1 hd hw

theorem boundary_uniform :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m in atTop, ∀ k h, Feasible m k h → Boundary m k →
      LocalEnergy m k h D := by
  obtain ⟨B,hB⟩ := W_bounded
  refine ⟨2*Real.sqrt |B|,by positivity,?_⟩
  filter_upwards [hB] with m hw k h hf hb
  apply boundary_energy hf hb (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (abs_nonneg _)]
  exact hw.trans (le_abs_self _)

theorem ratio_of_local (k h : ℕ → ℕ) (hf : ∀ᶠ m in atTop, Feasible m (k m) (h m))
    {D : ℝ} (hd : 0 ≤ D) (hv : ∀ᶠ m in atTop, LocalEnergy m (k m) (h m) D) :
    Tendsto (fun m ↦ (count m (k m) (h m) : ℝ) / mainTerm m (k m) (h m)) atTop (𝓝 1) := by
  apply ratio_of_Q interior_estimate k h hf
  obtain ⟨C,hc⟩ := active_Q D hd
  have ht : Tendsto (fun m : ℕ ↦ C / (m:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hz : Tendsto (fun m ↦ Q m (k m) (h m) - 1) atTop (𝓝 0) := by
    apply smaller ht
    filter_upwards [hc,hf,hv] with m hb hm he
    exact (hb _ _ hm he).trans (le_abs_self _)
  simpa using hz.add_const 1

theorem boundary_ratio (k h : ℕ → ℕ) (hf : ∀ᶠ m in atTop, Feasible m (k m) (h m))
    (hb : ∀ᶠ m in atTop, Boundary m (k m)) :
    Tendsto (fun m ↦ (count m (k m) (h m) : ℝ) / mainTerm m (k m) (h m)) atTop (𝓝 1) := by
  obtain ⟨D,hd,hv⟩ := boundary_uniform
  apply ratio_of_local k h hf hd
  filter_upwards [hf,hb,hv] with m hm hbm he
  exact he _ _ hm hbm

theorem boundary_heights (H : ℕ → ℕ) (hf : ∀ᶠ m in atTop, H m ≤ m^2)
    (hb : ∀ᶠ m in atTop, H m < m ∨ m^2 ≤ H m + m) :
    Tendsto (fun m ↦ (heightCount m (H m) : ℝ) / heightMain m (H m)) atTop (𝓝 1) := by
  apply boundary_ratio (fun m ↦ H m / m) (fun m ↦ H m % m)
  · filter_upwards [hf,eventually_ge_atTop 1] with m he hm
    exact feasible_height hm he
  filter_upwards [hb,eventually_ge_atTop 1] with m he hm
  rcases he with he | he
  · exact Or.inl (Nat.div_eq_of_lt he)
  apply Or.inr
  have ht : m-1 ≤ H m / m := by
    rw [Nat.le_div_iff_mul_le hm,Nat.sub_mul,one_mul,← sq]
    omega
  omega

end
end
end Sudoku.Rect
