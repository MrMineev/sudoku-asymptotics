module

public import Sudoku.RectangleFrame

/-! # Read heavy words exactly and keep the Fourier frame on the other words -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Network Network.Masking SymbolAction Finset Real
open scoped Classical BigOperators
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ} {c : ℝ}

def pinned (b : Fin k → Bool) := univ.filter (fun i ↦ b i)

def admissibleMarks (m : ℕ) (b : Fin k → Bool) :=
  univ.filter (fun p : Marks m k ↦ (∀ i, Light (p i)) ∧ ∀ i ∈ pinned b, p i = ∅)

theorem closed_marks (b : Fin k → Bool) (p : Marks m k) (hp : p ∈ admissibleMarks m b)
    (r : Marks m k) (hr : degree r = degree p) : r ∈ admissibleMarks m b := by
  have he (i) : (r i).card = (p i).card := congrArg Fin.val (congrFun hr i)
  obtain ⟨hl,hz⟩ := (mem_filter.mp hp).2
  exact mem_filter.mpr ⟨mem_univ _,fun i ↦ by unfold Light; rw [he]; exact hl i,
    fun i hi ↦ card_eq_zero.mp (by rw [he,hz i hi,card_empty])⟩

def pinWeight (b : Fin k → Bool) (y : Fin k → X m) : Weight m k := fun r ↦
  ∏ i ∈ pinned b, if (y i).val = r i then (Fintype.card (X m):ℝ) else 0

theorem pin_tensor (c : ℝ) (f : Placement m h) (b : Fin k → Bool) {p : Marks m k}
    (hp : p ∈ admissibleMarks m b) (x y : Fin k → X m) :
    tensor f (fun i ↦ testMatrix c (b i) (p i)) ((pinned b).piecewise y x) =
      √(discount c m) ^ (pinned b).card * measured f (pinWeight b y) p x := by
  rw [measured,mul_expect]
  apply expect_congr rfl
  intro z _
  rw [mul_assoc (sampleDensity f z),mul_left_comm,pinWeight,
    ← prod_const (s := pinned b),← mul_assoc (∏ _ ∈ pinned b, _),← prod_mul_distrib,
    pinned,prod_filter,← prod_mul_distrib]
  apply congrArg (sampleDensity f z * ·)
  apply prod_congr rfl
  intro i _
  by_cases hi : b i = true
  · have he := (mem_filter.mp hp).2.2 i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    simp [testMatrix,hi,probe,Matrix.one_apply,he,Pinning.component_empty,rows,
      Subtype.val_inj,mul_ite]
  have hl := (mem_filter.mp hp).2.1 i
  simp [testMatrix,hi,probe,hl,Matrix.mul_apply,component,Matrix.mulVec,dotProduct,rootMatrix]
  exact sum_congr rfl fun j _ ↦ by rw [polar_symm false j _]

theorem pin_cost (c : ℝ) (f : Placement m h) (b : Fin k → Bool) {p : Marks m k}
    (hp : p ∈ admissibleMarks m b) :
    probeCost c f b p = discount c m ^ (pinned b).card *
      𝔼 y, rms (measured f (pinWeight b y) p)^2 := by
  have := words_nonempty m
  have hd : 0 ≤ discount c m := (exp_pos _).le
  rw [probeCost,cost,rms_sq,← resample_set (pinned b),expect_comm]
  simp only [pin_tensor c f b hp,mul_pow,pow_right_comm (√(discount c m)) _ 2,
    sq_sqrt hd,← mul_expect,rms_sq]

theorem off_marks (c : ℝ) (f : Placement m h) (b : Fin k → Bool) {p : Marks m k}
    (hp : p ∉ admissibleMarks m b) : probeCost c f b p = 0 := by
  have hx : ∃ i, testMatrix c (b i) (p i) = 0 := by
    by_contra! hn
    apply hp
    refine mem_filter.mpr ⟨mem_univ _,fun i ↦ ?_,fun i hi ↦ ?_⟩
    · by_contra hl
      have hz : p i ≠ ∅ := fun h ↦ hl (by simp [Light,h])
      apply hn i
      cases hb : b i <;> simp [testMatrix,hz,probe,hl]
    by_contra hz
    exact hn i (by simp [testMatrix,(mem_filter.mp hi).2,hz])
  obtain ⟨i,hi⟩ := hx
  have he (x : Fin k → X m) (z : ColumnSample m k h) :
      ∏ j, testMatrix c (b j) (p j) (x j) (z.2 j) = 0 :=
    prod_eq_zero (mem_univ i) (by rw [hi]; rfl)
  simp [probeCost,cost,tensor,stackTensor,he,rms]

def exposedCost (f : Placement m h) (b : Fin k → Bool) :=
  𝔼 y, ∑ p ∈ admissibleMarks m b, rms (measured f (pinWeight b y) p)^2

theorem exposed_eq (c : ℝ) (f : Placement m h) (b : Fin k → Bool) :
    ∑ p, probeCost c f b p = discount c m ^ (pinned b).card * exposedCost f b := by
  rw [← sum_subset (subset_univ (admissibleMarks m b)) (fun _ _ hp ↦ off_marks c f b hp),
    exposedCost,expect_sum_comm,mul_sum]
  exact sum_congr rfl fun _ hp ↦ pin_cost c f b hp

theorem exposed_bound (hc : Hybrid c m) (f : Placement m h) (b : Fin k → Bool) :
    block f b ≤ discount c m ^ (pinned b).card * exposedCost f b :=
  (block_bound hc f b).trans_eq (exposed_eq c f b)

theorem exposed_leaf (c : ℝ) (f : Placement m h) (i : Fin k) :
    probeCost c f (singleHigh i) (emptyMask m k) ≤ discount c m * exposedCost f (singleHigh i) := by
  have he : pinned (singleHigh i) = {i} := by
    ext j
    rw [pinned,mem_filter]
    by_cases hj : j = i <;> simp [singleHigh,hj]
  have hs := exposed_eq c f (singleHigh i)
  rw [he,card_singleton,pow_one] at hs
  rw [← hs]
  exact single_le_sum (f := probeCost c f (singleHigh i)) (fun _ _ ↦ sq_nonneg _) (mem_univ _)

theorem exposed_fourier (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) (f : Placement m h)
    (b : Fin k → Bool) {B : ℝ} (he : ∀ y : Fin k → X m, ∃ a : (Index m k → Fin q) → Centre m k,
      ∑ p ∈ admissibleMarks m b, massSq (transform f (pinWeight b y) ζ a) p ≤ B) :
    exposedCost f b ≤ B := by
  have := words_nonempty m
  unfold exposedCost
  rw [← Fintype.expect_const (ι := Fin k → X m) B]
  apply expect_le_expect
  intro y _
  obtain ⟨a,ha⟩ := he y
  exact (frame_bound hz hq f _ a _ (closed_marks b)).trans ha

def lightMasks (m k : ℕ) :=
  (univ : Finset (Marks m k)).erase (emptyMask m k) |>.filter fun p ↦ ∀ i, Light (p i)

def leafMasks (m : ℕ) (i : Fin k) :=
  ((univ : Finset (Positions m)).erase ∅ |>.filter Light).image (singleMask i)

theorem closed_light (p : Marks m k) (hp : p ∈ lightMasks m k)
    (r : Marks m k) (hr : degree r = degree p) : r ∈ lightMasks m k := by
  have he (i) : (r i).card = (p i).card := congrArg Fin.val (congrFun hr i)
  obtain ⟨hn,hl⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,fun i ↦ ?_⟩
  · rintro rfl
    exact (mem_erase.mp hn).1 (funext fun i ↦ card_eq_zero.mp (he i).symm)
  unfold Light
  rw [he]
  exact hl i

theorem closed_leaf (i : Fin k) (p : Marks m k) (hp : p ∈ leafMasks m i)
    (r : Marks m k) (hr : degree r = degree p) : r ∈ leafMasks m i := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
  have he (j) : (r j).card = (singleMask i S j).card := congrArg Fin.val (congrFun hr j)
  have hi : (r i).card = S.card := by simpa [singleMask] using he i
  obtain ⟨hn,hl⟩ := mem_filter.mp hS
  refine mem_image.mpr ⟨r i,mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩,?_⟩
  · exact fun h ↦ (mem_erase.mp hn).1 (card_eq_zero.mp (hi.symm.trans (by rw [h,card_empty])))
  · unfold Light
    rw [hi]
    exact hl
  funext j
  by_cases hj : j = i
  · simp [singleMask,hj]
  have hz : r j = ∅ := card_eq_zero.mp (by simpa [singleMask,hj,emptyMask] using he j)
  simp [singleMask,hj,emptyMask,hz]

theorem measured_one (f : Placement m h) (p : Marks m k) : measured f 1 p = read f p := by
  funext x
  simp [measured,read,stackTensor]

theorem light_fourier (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) (f : Placement m h)
    (a : (Index m k → Fin q) → Centre m k) :
    lightSum k f ≤ ∑ p ∈ lightMasks m k, massSq (transform f 1 ζ a) p := by
  simpa only [measured_one,lightSum,lightMasks] using frame_bound hz hq f 1 a _ closed_light

theorem leaf_fourier (hz : IsPrimitiveRoot ζ q) (hq : m^2 < q) (f : Placement m h)
    (a : (Index m k → Fin q) → Centre m k) (i : Fin k) :
    leafSum f i ≤ ∑ p ∈ leafMasks m i, massSq (transform f 1 ζ a) p := by
  have ht := frame_bound hz hq f 1 a _ (closed_leaf i)
  simp only [measured_one] at ht
  apply le_trans _ ht
  rw [leafMasks,sum_image]
  · exact le_rfl
  intro S _ T _ he
  simpa [singleMask] using congrFun he i

theorem spectrum_bound (hc : Hybrid c m) (hf : Feasible m k h) (f : Placement m h)
    {D : ℝ} (hs : ∀ i : Fin k,
      leafSum f i + discount c m * exposedCost f (singleHigh i) ≤ (D / m)^2)
    (ht : lightSum k f + highSum k f ≤ ((k:ℝ)/m * D)^2) : SpectrumBound k f D := by
  refine ⟨fun i ↦ ?_,(stack_bound hc hf f).trans (add_le_add le_rfl ht)⟩
  exact (leaf_bound hc hf f i).trans ((add_le_add le_rfl (exposed_leaf c f i)).trans (hs i))

end
end
end Sudoku.Rect.Stack
