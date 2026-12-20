module

public import Sudoku.RootDecay

/-! # Keep the marked frame only below the row limit -/

namespace Sudoku.Network.Masking
@[expose] public section
open Matrix SymbolAction Finset Real Filter
open scoped Classical
noncomputable section
variable {m : ℕ}

theorem layer_norms (v : X m → ℝ) :
    ∑ t ∈ range (m^2+1), (layer m t *ᵥ v) ⬝ᵥ (layer m t *ᵥ v) = v ⬝ᵥ v := by
  conv_rhs => rhs; rw [← one_mulVec v,← layer_sum m,sum_mulVec]
  rw [dotProduct_sum]
  apply sum_congr rfl
  intro t ht
  conv_lhs => lhs; rw [← layer_symm m t,mulVec_transpose]
  rw [← dotProduct_mulVec,mulVec_mulVec,layer_idem (Nat.le_of_lt_succ (mem_range.mp ht))]

def Light (S : Positions m) := limitFactor * S.card ≤ (m:ℝ)^2

abbrev Choice (m : ℕ) := Option (Positions m)

def test (c : ℝ) (v : X m → ℝ) : Choice m → X m → ℝ
  | none => √(discount c m) • ((Fintype.card (X m):ℝ) • v)
  | some S => if Light S then marked S *ᵥ (rootMatrix m *ᵥ v) else 0

def heavy (m t : ℕ) := decide ((m:ℝ)^2 < limitFactor * t)

def part (m : ℕ) (b : Bool) :=
  (∑ t ∈ range (m^2+1), if heavy m t = b then layer m t else 0) * rootMatrix m

theorem layer_part (b : Bool) {t : ℕ} (ht : t ≤ m^2) :
    layer m t * part m b = if heavy m t = b then layer m t * rootMatrix m else 0 := by
  rw [part,← Matrix.mul_assoc,Finset.mul_sum,sum_eq_single_of_mem t
    (mem_range.mpr (Nat.lt_succ_of_le ht))]
  · split <;> simp [layer_idem ht]
  intro u hu hne
  split
  · have he (i j : ℕ) (h : j < i) (hi : i ≤ m^2) :
        layer m i * layer m j = 0 := by
      conv_lhs => rhs; rw [← cutoff_layer (h.le.trans hi)]
      rw [← Matrix.mul_assoc,layer_lower h hi,Matrix.zero_mul]
    rcases lt_or_gt_of_ne hne with h | h
    · exact he t u h ht
    exact transpose_nested (layer_symm _ _) (layer_symm _ _) transpose_zero
      (he u t h (Nat.le_of_lt_succ (mem_range.mp hu)))
  rw [Matrix.mul_zero]

theorem part_norm (b : Bool) (v : X m → ℝ) :
    (part m b *ᵥ v) ⬝ᵥ (part m b *ᵥ v) =
      ∑ t ∈ range (m^2+1), if heavy m t = b then
        (layer m t *ᵥ (rootMatrix m *ᵥ v)) ⬝ᵥ (layer m t *ᵥ (rootMatrix m *ᵥ v)) else 0 := by
  rw [← layer_norms]
  apply sum_congr rfl
  intro t ht
  rw [mulVec_mulVec,layer_part b (Nat.le_of_lt_succ (mem_range.mp ht))]
  split <;> simp [mulVec_mulVec]

theorem split_norm (v : X m → ℝ) :
    (rootMatrix m *ᵥ v) ⬝ᵥ (rootMatrix m *ᵥ v) =
      ∑ b, (part m b *ᵥ v) ⬝ᵥ (part m b *ᵥ v) := by
  simp only [part_norm]
  rw [sum_comm,← layer_norms]
  simp

def Hybrid (c : ℝ) (m : ℕ) : Prop := ∀ (b : Bool) (v : X m → ℝ),
  (part m b *ᵥ v) ⬝ᵥ (part m b *ᵥ v) ≤
    ∑ o : Choice m, if o.isNone = b then test c v o ⬝ᵥ test c v o else 0

theorem hybrid_frame : ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, Hybrid c m := by
  obtain ⟨c,hc,h⟩ := root_decay
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with m hm b v
  let a := (Fintype.card (X m):ℝ)
  have hd : 0 ≤ discount c m := (exp_pos _).le
  have hn : test c v none ⬝ᵥ test c v none =
      discount c m * ((a • v) ⬝ᵥ (a • v)) := by
    change (√(discount c m) • (a • v)) ⬝ᵥ (√(discount c m) • (a • v)) = _
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,sq_sqrt hd]
  have he (f : Positions m → ℝ) :
      ∑ S, f S = ∑ t ∈ range (m^2+1), ∑ S ∈ marks m t, f S := by
    have hu : (univ : Finset (Positions m)) = (univ : Positions m).powerset := by ext; simp
    rw [hu,sum_powerset,card_univ,show Fintype.card (Symbol m) = m^2 from Fintype.card_fin _]
    rfl
  rw [part_norm,Fintype.sum_option]
  cases b
  case true =>
    simp only [Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_false,
      ite_true,sum_const_zero,add_zero,hn]
    rw [← layer_norms (a • v),mul_sum]
    apply sum_le_sum
    intro t ht
    have hu := Nat.le_of_lt_succ (mem_range.mp ht)
    split
    · rename_i hh
      rw [mulVec_mulVec,← root_layer,← mulVec_mulVec,mulVec_smul]
      exact hm t (of_decide_eq_true hh) hu _ (by rw [mulVec_mulVec,layer_idem hu])
    exact mul_nonneg hd (SymbolAction.norm_nonneg _)
  simp only [Option.isNone_none,Option.isNone_some,Bool.true_eq_false,ite_false,
    ite_true,zero_add]
  rw [he]
  apply sum_le_sum
  intro t ht
  have hu := Nat.le_of_lt_succ (mem_range.mp ht)
  split
  · rename_i hh
    have hl : limitFactor * t ≤ (m:ℝ)^2 := by simpa [heavy] using hh
    have hb := cutoff_frame (layer m t *ᵥ (rootMatrix m *ᵥ v)) t
    rw [mulVec_mulVec,cutoff_layer hu] at hb
    apply hb.trans_eq
    apply sum_congr rfl
    intro S hs
    have hs' : Light S := by unfold Light; rwa [mem_marks.mp hs]
    rw [test,ite_eq_left hs',marked,mem_marks.mp hs,← mulVec_mulVec]
  exact sum_nonneg fun _ _ ↦ SymbolAction.norm_nonneg _

end
end
end Sudoku.Network.Masking
