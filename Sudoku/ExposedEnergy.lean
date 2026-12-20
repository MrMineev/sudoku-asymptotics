module

public import Sudoku.HybridTensor
public import Sudoku.LimitedEnergy

/-! # Separate the cost of exposing whole words from the low-degree sum -/

namespace Sudoku.Network.Masking
@[expose] public section
open Finset Matrix Real Filter SymbolAction
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ} {c : ℝ}

def exposed (b : Fin m → Bool) := univ.filter fun i ↦ b i = true

def rawExposed (b : Fin m → Bool) :=
  ∑ p ∈ univ.filter (fun p : PlanRows m ↦ pattern p = b), hybridEnergy 0 p

def smallTotal (m : ℕ) :=
  ∑ p ∈ univ.filter (fun p : Mask m ↦ markCount p < lower m), markedEnergy p

theorem extract_discount (p : PlanRows m) :
    hybridEnergy c p = discount c m ^ (exposed (pattern p)).card * hybridEnergy 0 p := by
  have he (x : Labels m) : rowTensor (fun i w j ↦ probe c (p i) j w) x =
      √(discount c m) ^ (exposed (pattern p)).card *
        rowTensor (fun i w j ↦ probe 0 (p i) j w) x := by
    rw [rowTensor,rowTensor,← prod_const,mul_expect]
    apply expect_congr rfl
    intro z _
    rw [exposed,prod_filter,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    cases h : p i with
    | none => simp [pattern,h,probe,discount]
    | some S => simp [pattern,h,probe]
  have hd : 0 ≤ discount c m := (exp_pos _).le
  simp only [hybridEnergy,rowCost,rms_sq,he,mul_pow,pow_right_comm (√(discount c m)) _ 2,
    sq_sqrt hd,mul_expect]

theorem sector_exposed (h : Hybrid c m) (b : Fin m → Bool) :
    sector b ≤ discount c m ^ (exposed b).card * rawExposed b := by
  apply (sector_bound h b).trans_eq
  rw [rawExposed,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [extract_discount,(mem_filter.mp hp).2]

def allSome (p : Mask m) : PlanRows m := fun i ↦ some (p i)

theorem unexposed (p : Mask m) :
    hybridEnergy 0 (allSome p) = if limited p then markedEnergy p else 0 := by
  split
  · rename_i hp
    have he : (fun i w j ↦ probe 0 (allSome p i) j w) = selected (fullRoot m) univ p := by
      funext i w j
      have hi : Light (p i) := hp i
      simp only [selected,mem_univ,ite_true,allSome,probe,ite_eq_left hi,Matrix.mul_apply,
        mulVec,dotProduct,rootMatrix,of_apply,fullRoot]
      exact sum_congr rfl fun k _ ↦ by rw [polar_symm false k w]
    rw [hybridEnergy,rowCost,he,markedEnergy]
  rename_i hp
  obtain ⟨i,hi⟩ := not_forall.mp hp
  have he (x : Labels m) : rowTensor (fun i w j ↦ probe 0 (allSome p i) j w) x = 0 := by
    apply expect_eq_zero
    intro z _
    apply prod_eq_zero (mem_univ i)
    simp [allSome,probe,show ¬Light (p i) from hi]
  simp [hybridEnergy,rowCost,rms_sq,he]

theorem empty_bound (m : ℕ) :
    rawExposed (fun _ : Fin m ↦ false) ≤ smallTotal m + ∑ p ∈ bulk m (lower m), markedEnergy p := by
  have hs : univ.filter (fun p : PlanRows m ↦ pattern p = fun _ ↦ false) = univ.image allSome := by
    ext p
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro he
      have hn (i) : p i ≠ none := fun h ↦ by
        have hi := congrFun he i
        simp [pattern,h] at hi
      refine ⟨fun i ↦ (p i).get (Option.ne_none_iff_isSome.mp (hn i)),?_⟩
      funext i
      exact Option.some_get _
    · rintro ⟨p,rfl⟩
      rfl
  have hi : Function.Injective (allSome (m := m)) :=
    fun _ _ h ↦ funext fun i ↦ Option.some.inj (congrFun h i)
  rw [rawExposed,hs,sum_image hi.injOn,smallTotal,bulk,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [unexposed]
  by_cases hl : markCount p < lower m
  · simp only [hl,not_le.mpr hl,false_and,ite_true,ite_false,add_zero]
    split
    · exact le_rfl
    exact sq_nonneg _
  simp [hl,le_of_not_gt hl]

def wholeTotal (m : ℕ) :=
  ∑ b ∈ (univ : Finset (Fin m → Bool)).erase (fun _ ↦ false), sector b

theorem W_split :
    ∀ᶠ m : ℕ in atTop, W m ≤ smallTotal m + wholeTotal m := by
  obtain ⟨c,hc,h⟩ := hybrid_frame
  filter_upwards [h,bulk_energy] with m hm hb
  have hu := W_sectors m
  rw [← add_sum_erase _ _ (mem_univ (fun _ ↦ false))] at hu
  have he := sector_exposed hm (fun _ ↦ false)
  simp only [exposed,Bool.false_eq_true,filter_false,card_empty,pow_zero,one_mul] at he
  unfold wholeTotal
  linarith [empty_bound m,hb (lower m) (Nat.le_ceil _),
    exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m))]

end
end
end Sudoku.Network.Masking
