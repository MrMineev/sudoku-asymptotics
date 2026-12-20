module

public import Sudoku.WeightedFrame

/-! # Whole-word exposure as a weighted frame on the remaining rows -/

namespace Sudoku.Pinning
@[expose] public section
open Network Masking SymbolAction Finset Matrix Compression
open scoped Classical BigOperators
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

theorem component_empty (w x : X m) : component ∅ w x = 1 := by
  have := words_nonempty m
  let f := fun j ↦ 1 + polar m false w j
  have he : component ∅ w = SymbolAction.project ∅ *ᵥ f := by
    rw [component,marked,card_empty,layer,project_cutoff (by simp) (Nat.zero_le _)]
  have h (j) : component ∅ w j = component ∅ w x := by
    rw [he]
    exact project_local _ _ (by simp)
  have ht : (𝔼 j, component ∅ w j) = 𝔼 j, f j := by
    simp only [he,project_apply]
    rw [expect_comm,← expect_const (fixing_nonempty ∅) (𝔼 j, f j)]
    exact expect_congr rfl fun σ _ ↦ Fintype.expect_equiv (act σ) _ _ fun _ ↦ rfl
  have hu : (𝔼 j, polar m false w j) = 0 := by
    rw [expect_univ,(polar_feature m false).centred,smul_zero]
  simpa only [h,f,expect_add_distrib,hu,add_zero,Fintype.expect_const] using ht

def weight (H : Finset (Fin m)) (y : Labels m) : Weight m := fun r ↦
  ∏ i ∈ H, if (y i).val = (fun s ↦ r s i) then volume m else 0

def allowed (H : Finset (Fin m)) :=
  univ.filter fun p : Mask m ↦ limited p ∧ ∀ i ∈ H, p i = ∅

theorem allowed_degree (H : Finset (Fin m)) (p : Mask m) (hp : p ∈ allowed H)
    (r : Mask m) (hr : degrees r = degrees p) : r ∈ allowed H := by
  have he (i) : (r i).card = (p i).card := congrArg Fin.val (congrFun hr i)
  obtain ⟨hl,hz⟩ := (mem_filter.mp hp).2
  exact mem_filter.mpr ⟨mem_univ _,fun i ↦ by rw [he]; exact hl i,
    fun i hi ↦ card_eq_zero.mp (by rw [he,hz i hi,card_empty])⟩

def plan (b : Fin m → Bool) (p : Mask m) : PlanRows m :=
  fun i ↦ if b i then none else some (p i)

def bare (p : PlanRows m) : Mask m := fun i ↦ (p i).getD ∅

theorem bare_plan (b : Fin m → Bool) {p : Mask m} (hp : p ∈ allowed (exposed b)) :
    bare (plan b p) = p := by
  funext i
  by_cases hi : b i = true
  · simp [bare,plan,hi,(mem_filter.mp hp).2.2 i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
  simp [bare,plan,hi]

theorem raw_sum (b : Fin m → Bool) :
    rawExposed b = ∑ p ∈ allowed (exposed b), hybridEnergy 0 (plan b p) := by
  let P := univ.filter (fun p : PlanRows m ↦ pattern p = b)
  have he : (allowed (exposed b)).image (plan b) = P.filter (fun p ↦ limited (bare p)) := by
    ext p
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨r,hr,rfl⟩
      rw [bare_plan b hr]
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(mem_filter.mp hr).2.1⟩
      funext i
      cases h : b i <;> simp [pattern,plan,h]
    rintro ⟨hp,hl⟩
    have hb := (mem_filter.mp hp).2
    subst b
    refine ⟨bare p,mem_filter.mpr ⟨mem_univ _,hl,?_⟩,?_⟩
    · intro i hi
      have hn : p i = none := by simpa [pattern] using (mem_filter.mp hi).2
      simp [bare,hn]
    funext i
    cases h : p i <;> simp [bare,plan,pattern,h]
  have hi : Set.InjOn (plan b) (↑(allowed (exposed b))) := fun p hp r hr h ↦
    (bare_plan b hp).symm.trans ((congrArg bare h).trans (bare_plan b hr))
  rw [← sum_image hi,he,sum_filter]
  apply sum_congr rfl
  intro p _
  split
  · rfl
  rename_i hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have hz : probe 0 (p i) = 0 := by
    cases h : p i with
    | none => simp [bare,h] at hi
    | some S =>
      have hh : ¬Light S := by simpa [bare,h,Light] using hi
      simp [probe,hh]
  have hv (x : Labels m) : rowTensor (fun i w j ↦ probe 0 (p i) j w) x = 0 := by
    apply expect_eq_zero
    exact fun _ _ ↦ prod_eq_zero (mem_univ i) (by simp [hz])
  simp [hybridEnergy,rowCost,rms_sq,hv]

theorem pinned_readout (b : Fin m → Bool) {p : Mask m} (hp : p ∈ allowed (exposed b))
    (x y : Labels m) : rowTensor (fun i w j ↦ probe 0 (plan b p i) j w)
      ((exposed b).piecewise y x) = readout (weight (exposed b) y) p x := by
  apply expect_congr rfl
  intro z _
  rw [weight,exposed,prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : b i = true
  · have he := (mem_filter.mp hp).2.2 i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have hv : (fun s ↦ ((sampleEquiv m).symm z).val s i) = (z.val i).val := rfl
    simp [plan,hi,probe,discount,Matrix.one_apply,he,component_empty,hv,
      Subtype.val_inj,volume]
  have hl : Light (p i) := (mem_filter.mp hp).2.1 i
  simp [plan,hi,probe,hl,Matrix.mul_apply,component,mulVec,dotProduct,rootMatrix]
  exact sum_congr rfl fun j _ ↦ by rw [polar_symm false j _]

theorem raw_pinned (b : Fin m → Bool) :
    rawExposed b = 𝔼 y : Labels m, ∑ p ∈ allowed (exposed b),
      𝔼 x, readout (weight (exposed b) y) p x ^ 2 := by
  have := words_nonempty m
  rw [raw_sum,expect_sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [hybridEnergy,rowCost,rms_sq,← resample_set (exposed b),expect_comm]
  simp only [pinned_readout b hp]

theorem raw_fourier (b : Fin m → Bool) (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q)
    {B : ℝ} (h : ∀ y : Labels m, ∃ c : Frequencies m q → Centres m,
      (∑ k, joint (allowed (exposed b))
        (spectrum (weight (exposed b) y) (phase ζ k) (c k))) / (q:ℝ)^(m^2) /
          skeletonCount m ≤ B) : rawExposed b ≤ B^2 := by
  have := words_nonempty m
  rw [raw_pinned,← Fintype.expect_const (ι := Labels m) (B^2)]
  apply expect_le_expect
  intro y _
  obtain ⟨c,hc⟩ := h y
  have he := (weighted_frame _ hz hq c _ (allowed_degree _)).trans hc
  exact (Real.sqrt_le_iff.mp he).2

end
end
end Sudoku.Pinning
