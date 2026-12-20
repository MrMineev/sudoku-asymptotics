module

public import Sudoku.OrbitFrame

/-! # One common sparse test for an arbitrary finite family of slices -/

namespace Sudoku.Compression
@[expose] public section
open Finset Filter Real Matrix Network.Letters
open scoped Classical
noncomputable section
variable {m r s : ℕ} {η C : ℝ}

def significant (m : ℕ) (C : ℝ) : Submodule ℂ (Vec m) :=
  Submodule.span ℂ {v | ∃ (a : ℝ) (w : X m → ℝ),
    exp (-C * (m:ℝ)^2) ≤ a ∧ (transition m)^4 *ᵥ w = a • w ∧ v = extend w}

def test (r s : ℕ) (U : LetterMap m) (x : Vec m) :=
  cut m r s *ᵥ (star (tensor U) *ᵥ x)

variable {ι : Type} [Fintype ι]

theorem average_upper {A : WordMap m} (ha : A ∈ averages (cut m r s))
    (v : ι → Vec m) {c : ℝ}
    (h : ∀ U ∈ unitaryGroup (Fin m) ℂ, ∑ i, mass (test r s U (v i)) ≤ c) :
    ∑ i, form A (v i) ≤ c := by
  have ht : -A ∈ averages (-(cut m r s)) := by
    apply average_rule ha (s := {B | -B ∈ averages (-cut m r s)})
    · exact isClosed_closure.preimage continuous_neg
    · intro B hb D hd a b ha' hb' hab
      change -(a • B + b • D) ∈ averages (-cut m r s)
      rw [neg_add,← smul_neg,← smul_neg]
      exact (convex_convexHull ℝ (turns (-cut m r s))).closure hb hd ha' hb' hab
    intro U hu
    apply subset_closure
    apply subset_convexHull
    exact ⟨U,hu,by rw [mul_neg,neg_mul]⟩
  have hn (B : WordMap m) (x : Vec m) : form (-B) x = -form B x := by
    simp [form,neg_mulVec]
  apply neg_le_neg_iff.mp
  rw [← sum_neg_distrib]
  simp_rw [← hn]
  apply form_average ht
  intro U hu
  simp only [mul_neg,neg_mul,hn,turn_form,sum_neg_distrib]
  exact neg_le_neg (h U hu)

theorem common_test (hr : r ≤ m) {d : ℝ} (hd : (cost m r s : ℝ) < d)
    (x v : ι → Vec m) (hv : ∀ i, v i ∈ orbit m r s)
    (he : ∀ i, (star (x i) ⬝ᵥ v i).re = mass (v i)) :
    ∃ U ∈ unitaryGroup (Fin m) ℂ, ∑ i, mass (v i) ≤ d * ∑ i, mass (test r s U (x i)) := by
  obtain ⟨A,ha,hh⟩ := orbit_frame hr s
  have hd' : 0 < d := (Nat.cast_nonneg _).trans_lt hd
  have ht : ∑ i, mass (v i) ≤ (cost m r s : ℝ) * ∑ i, form A (x i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ hh _ _ (hv i) (he i)
  by_contra! hn
  have hp : 0 < ∑ i, mass (v i) := lt_of_le_of_lt
    (mul_nonneg hd'.le (sum_nonneg fun i _ ↦ by rw [mass_eq]; exact sq_nonneg _))
    (hn 1 (one_mem _))
  have hu := average_upper ha x (c := (∑ i, mass (v i))/d) (fun U hU ↦
    (le_div_iff₀' hd').mpr (hn U hU).le)
  exact (not_lt.mpr ht) ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans_lt
    (by rw [← mul_div_assoc,div_lt_iff₀ hd',mul_comm _ d]; exact mul_lt_mul_of_pos_right hd hp))

theorem spectral_test (hc : 0 < C) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ {ι : Type} [Fintype ι] (x v : ι → Vec m),
      (∀ i, v i ∈ significant m C) → (∀ i, (star (x i) ⬝ᵥ v i).re = mass (v i)) →
      ∃ U ∈ unitaryGroup (Fin m) ℂ, ∑ i, mass (v i) ≤ exp (η * (m:ℝ)^2) *
        ∑ i, mass (test (4*m.sqrt) ⌊ε * (m:ℝ)^2⌋₊ U (x i)) := by
  obtain ⟨ε,hε,hd⟩ := cost_small (half_pos hη)
  refine ⟨ε,hε,?_⟩
  filter_upwards [hd,spectral_orbit hc hε,eventually_ge_atTop 16] with m hm ho hm'
  have hr : 4*m.sqrt ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.le_sqrt.mpr hm' : 4 ≤ m.sqrt)).trans (Nat.sqrt_le m)
  have hs : significant m C ≤ orbit m (4*m.sqrt) ⌊ε * (m:ℝ)^2⌋₊ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,w,ha,hw,rfl⟩
    exact ho a ha w hw
  intro ι _ x v hv he
  have hp : 0 < m := by omega
  exact common_test hr ((hm _ (Nat.floor_le (by positivity))).trans_lt
    (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (half_lt_self hη) (by positivity))))
    x v (fun i ↦ hs (hv i)) he

end
end
end Sudoku.Compression
