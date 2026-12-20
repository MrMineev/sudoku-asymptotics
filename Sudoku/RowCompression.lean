module

public import Sudoku.SectorModes

/-! # One thin test for every slice of a sector row -/

namespace Sudoku.Compression
@[expose] public section
open Network Masking Matrix Finset Real Filter
open scoped Classical
noncomputable section
variable {m : ℕ} {c L γ η : ℝ}

theorem saving_pos (c : ℝ) (b : Bool) (m : ℕ) : 0 < saving c b m := by
  unfold saving discount
  split <;> positivity

theorem saving_lower (hc : 0 < c) (b : Bool) (m : ℕ) : discount c m ≤ saving c b m := by
  unfold saving
  split
  · exact le_rfl
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

def kept (d : ℝ) (b : Bool) (m : ℕ) :=
  univ.filter fun i : X m ↦ discount d m * volume m ^ 2 ≤ rate b i ^ 2

theorem kept_mem (d : ℝ) (b : Bool) (x : Vec m) :
    project b (kept d b m) x ∈ significant m (4*d) := by
  apply Submodule.sum_mem
  intro i _
  dsimp only
  split
  · rename_i hi
    have ht := (mem_filter.mp hi).2
    have hv := volume_pos m
    have hp : 0 < discount d m := exp_pos _
    have hn : rate b i ≠ 0 := by
      intro h
      rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
      exact (not_lt.mpr ht) (by positivity)
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨_,_,?_,part_transition hn ((herm m b).mulVec_eigenvectorBasis i),rfl⟩
    have he : discount d m ≤ (rate b i / volume m)^2 := by
      rw [div_pow,le_div_iff₀ (by positivity)]
      exact ht
    have h4 := pow_le_pow_left₀ hp.le he 4
    rw [← pow_mul] at h4
    apply le_trans _ h4
    rw [discount,← exp_nat_mul,exp_le_exp]
    push_cast
    exact le_of_eq (by ring)
  rw [zero_smul]
  exact Submodule.zero_mem _

def charge (c : ℝ) (b : Bool) (m : ℕ) := saving c b m * volume m ^ 2

theorem charge_pos (c : ℝ) (b : Bool) (m : ℕ) : 0 < charge c b m :=
  mul_pos (saving_pos _ _ _) (pow_pos (volume_pos _) _)

theorem split_image (hc : 0 < c) (hm : Hybrid c m) (b : Bool) (x : Vec m) (L : ℝ) :
    mass (lifted m b *ᵥ x) ≤ charge c b m *
      (mass (project b (kept (c+2*L) b m) x) + discount (2*L) m * mass x) := by
  have hd : 0 < discount (2*L) m := exp_pos _
  have ha := charge_pos c b m
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (analyse_bound b x) hd.le)) ha.le)
  rw [lifted_mass,project,synth_mass,Finset.mul_sum,← sum_add_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  split
  · have ht : rate b i ^ 2 ≤ charge c b m := part_rate hm
      ((basis_pair b i i).trans (ite_eq_left rfl)) ((herm m b).mulVec_eigenvectorBasis i)
    exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) ha.le)
  rename_i hi
  have ht := le_of_not_ge (fun h ↦ hi (mem_filter.mpr ⟨mem_univ _,h⟩) :
    ¬ discount (c+2*L) m * volume m ^ 2 ≤ rate b i ^ 2)
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right (ht.trans _) (sq_nonneg _)
  rw [charge,mul_right_comm]
  have he : discount (c+2*L) m = discount c m * discount (2*L) m := by
    rw [discount,discount,discount,← exp_add]
    congr 1
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (saving_lower hc b m) hd.le) (sq_nonneg _)

def Compressible (c γ η : ℝ) (m : ℕ) : Prop :=
  ∀ (b : Bool) {ι : Type} [Fintype ι] (x : ι → Vec m),
    ∃ A : LetterMap m, Thin γ A ∧ ∑ i, mass (lifted m b *ᵥ x i) ≤
      (charge c b m * exp (η * (m:ℝ)^2)) * ∑ i, mass (tensor A *ᵥ x i)

theorem compressible (hc : 0 < c) (hγ : 0 < γ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, Hybrid c m → Compressible c γ η m := by
  obtain ⟨L,hL,ht⟩ := damped_test hγ (half_pos hη)
  obtain ⟨n,hn⟩ := exists_nat_ge (1/(η/2))
  filter_upwards [ht (4*(c+2*L)) (by positivity),eventually_ge_atTop n]
    with m h hm hh b ι _ x
  let v := fun i ↦ project b (kept (c+2*L) b m) (x i)
  obtain ⟨A,ha,hi,hv⟩ := h x v (fun _ ↦ kept_mem _ _ _) (fun _ ↦ project_pair _ _ _)
  refine ⟨A,ha,?_⟩
  apply (sum_le_sum fun i _ ↦ split_image hc hh b (x i) L).trans
  rw [← Finset.mul_sum,sum_add_distrib,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (charge_pos _ _ _).le
  have hb (i) : discount (2*L) m * mass (x i) ≤ mass (tensor A *ᵥ x i) := by
    rw [discount,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact hi _
  apply (add_le_add hv (sum_le_sum fun i _ ↦ hb i)).trans
  rw [← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ ↦ by rw [mass_eq]; positivity)
  have hn' : 1 ≤ η/2 * (m:ℝ)^2 := by
    apply (div_le_iff₀' (by positivity : 0 < η/2)).mp
    have hu := Nat.le_self_pow (by decide : 2 ≠ 0) m
    exact hn.trans (by exact_mod_cast hm.trans hu)
  have he : 2 ≤ exp (η/2 * (m:ℝ)^2) := by linarith [add_one_le_exp (η/2 * (m:ℝ)^2)]
  rw [show η * (m:ℝ)^2 = η/2 * m^2 + η/2 * m^2 by ring,exp_add]
  nlinarith

end
end
end Sudoku.Compression
