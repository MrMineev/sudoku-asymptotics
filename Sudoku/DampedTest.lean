module

public import Sudoku.PermutationPair

/-! # Replacing a sparse cut by an invertible contraction -/

namespace Sudoku.Compression
@[expose] public section
open Matrix Finset Real Filter
open scoped Classical
noncomputable section
variable {m r s : ℕ} {L γ : ℝ} {U A : LetterMap m}

theorem Thin.right (h : Thin γ A) (hu : U ∈ unitaryGroup _ ℂ) : Thin γ (A * U) := by
  refine ⟨fun z hz ↦ ?_,fun z hz ↦ ?_,?_⟩
  · rw [← mulVec_mulVec]
    exact h.pos _ ((length_unitary hu _).trans hz)
  · rw [← mulVec_mulVec]
    exact h.contract _ ((length_unitary hu _).trans hz)
  rw [star_mul,← mul_assoc,trace_mul_cycle,← mul_assoc,
    mem_unitaryGroup_iff.mp hu,one_mul]
  exact h.trace

def damp (m r : ℕ) (L : ℝ) : LetterMap m :=
  diagonal fun j ↦ if r ≤ j.val then (exp (-L) : ℂ) else 1

theorem damp_thin (hL : 0 < L) (hr : (r:ℝ) + m * exp (-L)^2 ≤ m * γ^2) :
    Thin γ (damp m r L) := by
  have he : exp (-L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hh (z : Fin m → ℂ) (hz : lengthSq z = 1) :
      exp (-L)^2 ≤ lengthSq (damp m r L *ᵥ z) ∧ lengthSq (damp m r L *ᵥ z) ≤ 1 := by
    rw [← mul_one (exp (-L)^2),← hz]
    simp only [lengthSq,Finset.mul_sum,damp,mulVec_diagonal,norm_mul,mul_pow]
    constructor
    · apply sum_le_sum
      intro i _
      split <;> simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),norm_one]
      · exact le_rfl
      gcongr
    apply sum_le_sum
    intro i _
    apply mul_le_of_le_one_left (sq_nonneg _)
    split
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact pow_le_one₀ (exp_pos _).le he
    simp
  refine ⟨fun z hz ↦ lt_of_lt_of_le (by positivity) (hh z hz).1,fun z hz ↦ (hh z hz).2,?_⟩
  have hc : #{i : Fin m | i.val < r} ≤ r := by
    conv_rhs => rw [← card_range r]
    exact card_le_card_of_injOn Fin.val (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
      Fin.val_injective.injOn
  rw [damp,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,
    trace_diagonal,Complex.re_sum]
  calc
    _ ≤ ∑ i : Fin m, ((if i.val < r then (1:ℝ) else 0) + exp (-L)^2) := by
      apply sum_le_sum
      intro i _
      rw [Pi.star_apply]
      split
      · rename_i hi
        rw [ite_eq_right (not_lt.mpr hi),zero_add,Complex.star_def,Complex.conj_ofReal,
          ← Complex.ofReal_mul,Complex.ofReal_re,sq]
      rename_i hi
      simp [lt_of_not_ge hi]
      positivity
    _ ≤ _ := by
      rw [sum_add_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact (add_le_add_left (Nat.cast_le.mpr hc) _).trans hr

theorem damp_eventually (hγ : 0 < γ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ m : ℕ in atTop, Thin γ (damp m (4*m.sqrt) L) := by
  obtain ⟨L,hL,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (half_pos hγ)))).exists
  refine ⟨L,hL,?_⟩
  obtain ⟨k,hk⟩ := exists_nat_ge (4/(γ/2)^2)
  filter_upwards [eventually_ge_atTop (k*k)] with m hm
  have hr : (4:ℝ) ≤ m.sqrt * (γ/2)^2 :=
    (div_le_iff₀ (by positivity)).mp (hk.trans (Nat.cast_le.mpr (Nat.le_sqrt.mpr hm)))
  have hs : (m.sqrt:ℝ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
  apply damp_thin hL
  push_cast
  have ha : 4*(m.sqrt:ℝ) ≤ m*(γ/2)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) m.sqrt),
      mul_le_mul_of_nonneg_right hs (sq_nonneg (γ/2))]
  have hb : (m:ℝ)*exp (-L)^2 ≤ m*(γ/2)^2 := by gcongr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg γ)]

theorem mass_length (x : Vec m) : mass x = lengthSq x := by
  simp [mass,lengthSq,dotProduct,Complex.conj_mul',← Complex.ofReal_pow]

def outside (r : ℕ) (x : Word m) := #{i | r ≤ (x i).val}

theorem damp_apply (r : ℕ) (L : ℝ) (x : Vec m) (y : Word m) :
    ‖(tensor (damp m r L) *ᵥ x) y‖^2 = exp (-2*L * outside r y) * ‖x y‖^2 := by
  have he : tensor (damp m r L) = diagonal
      (fun y ↦ (exp (-L) : ℂ) ^ outside r y) := by
    ext y z
    by_cases hy : y = z
    · subst z
      simp [damp,tensor,outside,prod_ite]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    rw [diagonal_apply_ne _ hy]
    exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)
  rw [he,mulVec_diagonal,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),mul_pow,← exp_nat_mul,← exp_nat_mul]
  push_cast
  congr 2
  ring

theorem damp_cost (hL : 0 < L) (r s : ℕ) (x : Vec m) :
    mass (cut m r s *ᵥ x) ≤ exp (2*L*s) * mass (tensor (damp m r L) *ᵥ x) := by
  rw [mass_length,mass_length,lengthSq,lengthSq,Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [damp_apply,← mul_assoc,← exp_add,cut,mulVec_diagonal]
  split
  · rename_i h
    rw [one_mul]
    apply le_mul_of_one_le_left (sq_nonneg _)
    rw [one_le_exp_iff]
    have ht : (outside r y : ℝ) ≤ s := Nat.cast_le.mpr h
    nlinarith
  rw [zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem damp_inverse (hL : 0 < L) (r : ℕ) (x : Vec m) :
    mass x ≤ exp (2*L*(m:ℝ)^2) * mass (tensor (damp m r L) *ᵥ x) := by
  have he : cut m r (m^2) *ᵥ x = x := by
    funext y
    have hs : Sparse r (m^2) y := (card_filter_le _ _).trans (by simp [Symbol])
    simp [cut,mulVec_diagonal,hs]
  have ht := damp_cost hL r (m^2) x
  rw [he,Nat.cast_pow] at ht
  exact ht

theorem damped_test {η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ C : ℝ, 0 < C → ∀ᶠ m : ℕ in atTop,
      ∀ {ι : Type} [Fintype ι] (x v : ι → Vec m),
      (∀ i, v i ∈ significant m C) → (∀ i, (star (x i) ⬝ᵥ v i).re = mass (v i)) →
      ∃ A : LetterMap m, Thin γ A ∧
        (∀ w : Vec m, mass w ≤ exp (2*L*(m:ℝ)^2) * mass (tensor A *ᵥ w)) ∧
        ∑ i, mass (v i) ≤ exp (η * (m:ℝ)^2) * ∑ i, mass (tensor A *ᵥ x i) := by
  obtain ⟨L,hL,hd⟩ := damp_eventually hγ
  obtain ⟨ε,hε,hcost⟩ := cost_small (show 0 < η/4 by positivity)
  let α := min ε (η/2 / (2*L))
  have hα : 0 < α := lt_min hε (by positivity)
  refine ⟨L,hL,fun C hC ↦ ?_⟩
  filter_upwards [hd,hcost,spectral_orbit hC hα,eventually_ge_atTop 16]
    with m hm hh ho hm' ι _ x v hv he
  let s := ⌊α * (m:ℝ)^2⌋₊
  have hs : (s:ℝ) ≤ α * (m:ℝ)^2 := Nat.floor_le (by positivity)
  have hr : 4*m.sqrt ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.le_sqrt.mpr hm' : 4 ≤ m.sqrt)).trans (Nat.sqrt_le m)
  have hp : 0 < m := by omega
  have ht : significant m C ≤ orbit m (4*m.sqrt) s := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,w,ha,hw,rfl⟩
    exact ho a ha w hw
  have ha := hh s (hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  obtain ⟨U,hu,hb⟩ := common_test hr (ha.trans_lt (exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right (show η/4 < η/2 by linarith) (by positivity))))
    x v (fun i ↦ ht (hv i)) he
  have hu' : star U ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff,star_star]
    exact Unitary.star_mul_self_of_mem hu
  refine ⟨_,hm.right hu',?_,?_⟩
  · intro w
    rw [tensor_mul,← mulVec_mulVec]
    simpa only [mass_unitary (tensor_unitary hu') w] using
      damp_inverse hL (4*m.sqrt) (tensor (star U) *ᵥ w)
  apply hb.trans
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [test,← tensor_star,tensor_mul,← mulVec_mulVec]
  apply (mul_le_mul_of_nonneg_left (damp_cost hL _ _ _) (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (by rw [mass_eq]; exact sq_nonneg _)
  rw [exp_le_exp]
  have hl : 2*L*α ≤ η/2 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_left hs hL.le]

end
end
end Sudoku.Compression
