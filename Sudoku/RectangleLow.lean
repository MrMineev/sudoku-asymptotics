module

public import Sudoku.RectangleGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absolute bounds on low-degree partial-stack frames -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network
open scoped Classical BigOperators
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ} {P : Finset (Marks m k)}

theorem size_add (P : Finset (Marks m k)) (f g : Tests m k) :
    size P (f+g) ≤ size P f + size P g := by
  rw [size_product,size_product,size_product,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  let J := P ×ˢ (univ : Finset (Labels m k))
  apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  apply le_trans (b := ∑ j ∈ J, (‖f j.1 j.2‖ + ‖g j.1 j.2‖)^2)
  · exact sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum,sq_sqrt
    (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_mul_le_sqrt_mul_sqrt J _ _) (by norm_num))) le_rfl

theorem size_sum {α : Type} (P : Finset (Marks m k)) (S : Finset α) (f : α → Tests m k) :
    size P (∑ i ∈ S, f i) ≤ ∑ i ∈ S, size P (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [size,massSq]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (size_add _ _ _).trans (add_le_add le_rfl ih)

theorem size_mesh (P : Finset (Marks m k)) (ζ : ℂ) (q : ℕ) (F : Array m k → Tests m k) :
    size P (mesh ζ q F) ≤ average ζ q (fun z ↦ size P (F z)) := by
  rw [mesh,size_smul,norm_inv,norm_pow,Complex.norm_natCast,average,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (size_sum _ _ _) (by positivity)

def expense (m L : ℕ) := (200 + 13 * log m) * L + 1

theorem flatCost_bound (hm : 0 < m) :
    exp (88+4*log m)^2 * flatCost m ≤ exp (200+10*log m) := by
  have he : flatCost m ≤ exp (12+2*log m) := by
    rw [exp_add,show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_nat_mul,exp_log (by positivity),
      show (12:ℝ) = 8+4 by norm_num,exp_add,flatCost]
    apply le_trans (b := exp 8 * m * (m * exp 4))
    · gcongr; linarith [add_one_le_exp 8]
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]; push_cast; linarith

theorem small_size (hm : 0 < m) (hk : k ≤ m) {L : ℕ} (hp : ∀ p ∈ P, total p ≤ L)
    (F : Tests m k) {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ p ∈ P, ∃ g : Labels m k → ℂ,
      (∀ x, F p x = ∑ y, g y * response p x y) ∧
      ∀ y, ‖g y‖ ≤ B * exp (88+4*log m)^total p) :
    size P F ≤ B * exp (expense m L) := by
  have hl := log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m)
  let t := ((m:ℝ)^3)⁻¹
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,mul_pow]
  apply le_trans (b := B^2 * exp ((200+13*log m)*L) * ∑ p ∈ P, t^total p)
  · rw [mul_sum]
    apply sum_le_sum
    intro p h
    obtain ⟨g,he,hg⟩ := hg p h
    apply (uniform_response hm F p g he hg).trans
    rw [mul_pow,mul_assoc,mul_assoc,← pow_mul,pow_mul',← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (pow_le_pow_left₀ (by unfold flatCost; positivity) (flatCost_bound hm) _).trans
    have ht : t = exp (-(3 * log m)) := by
      rw [exp_neg,show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log (by positivity)]
    rw [ht,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
    have ha := Nat.cast_le (α := ℝ) |>.mpr (hp p h)
    linarith [mul_le_mul_of_nonneg_left ha hl]
  have ht : ∑ p ∈ P, t^total p ≤ exp 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by unfold t; positivity)).trans
      (marks_mass hm hk)
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
  rw [mul_assoc,← exp_add,← exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [exp_le_exp,expense]
  push_cast
  linarith [mul_nonneg hl (Nat.cast_nonneg (α := ℝ) L),Nat.cast_nonneg (α := ℝ) L]

theorem rawPhase_eq (f : Placement m h) (z : Array m k) (c : Array m k → Centre m k) :
    rawPhase f 1 c z = (Fintype.card (BoxOrder m h) : ℂ)⁻¹ •
      ∑ σ, (multiplicity m k h : ℂ)⁻¹ • atPhase (permuted f σ) 1 z (c z) := by
  simp only [rawPhase,polynomial,atPhase,smul_sum,smul_smul,div_eq_inv_mul]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro a _
  congr 1
  ring

theorem small_phase (hm : 0 < m) (hk : k < m) {L : ℕ} (hp : ∀ p ∈ P, total p ≤ L)
    (f : Placement m h) (z : Array m k) (hz : ∀ e, ‖z e‖ = 1) :
    size P ((multiplicity m k h : ℂ)⁻¹ • atPhase f 1 z 0) ≤
      clipped f z * exp (expense m L) := by
  apply small_size hm hk.le hp _ (prod_nonneg fun _ _ ↦ le_max_of_le_left (norm_nonneg _))
  intro p _
  obtain ⟨a,_⟩ := generating_permanents hk f z
  have : Nonempty (Draw f k) := ⟨a⟩
  have hn : (multiplicity m k h : ℂ) ≠ 0 := by
    rw [← draw_card f]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine ⟨fun y ↦ (monomial z (target m k h))⁻¹ *
    markedFactors f z (insertions (fun _ ↦ false) y 0 p y),?_,?_⟩
  · intro x
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,unpinned_phase,draw_card,div_eq_mul_inv,
      ← mul_assoc,← mul_assoc,inv_mul_cancel₀ hn,one_mul,mul_sum]
    simp only [mul_assoc]
    rfl
  intro y
  rw [norm_mul,norm_inv,show ‖monomial z (target m k h)‖ = 1 by
    simp [monomial,norm_prod,norm_pow,hz],inv_one,one_mul]
  exact marked_clipped hm hk f z hz p y

theorem low_average (hm : 0 < m) (hk : k < m) {L : ℕ} (hp : ∀ p ∈ P, total p ≤ L)
    (hz : IsPrimitiveRoot ζ (m^6)) (f : Placement m h) {A : ℝ}
    (ha : ∀ g : Placement m h,
      average ζ (m^6) ((region m k)ᶜ.indicator (clipped g)) ≤ A) :
    size P (outerPart ζ (m^6) f 1 0) ≤ A * exp (expense m L) := by
  let B := (Fintype.card (BoxOrder m h) : ℝ)
  let T (σ : BoxOrder m h) := (region m k)ᶜ.indicator (clipped (permuted f σ))
  apply (size_mesh _ _ _ _).trans
  apply le_trans (b := average ζ (m^6) (fun z ↦
    B⁻¹ * (∑ σ, T σ z) * exp (expense m L)))
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro w _
    let z := phase ζ w
    have hu (e) : ‖z e‖ = 1 := by simp [z,phase,hz.norm'_eq_one (by positivity)]
    by_cases he : z ∈ (region m k)ᶜ
    · change size P ((region m k)ᶜ.indicator (rawPhase f 1 0) z) ≤
        B⁻¹ * (∑ σ, T σ z) * exp (expense m L)
      rw [Set.indicator_of_mem he,rawPhase_eq,size_smul,norm_inv,Complex.norm_natCast,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (size_sum _ _ _).trans
      rw [sum_mul]
      apply sum_le_sum
      intro σ _
      unfold T
      rw [Set.indicator_of_mem he]
      exact small_phase hm hk hp _ z hu
    simp [T,show phase ζ w ∉ (region m k)ᶜ from he,size,massSq]
  rw [average,← sum_mul,← mul_sum,sum_comm,mul_div_right_comm,mul_div_assoc,sum_div]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have hb : 0 < B := by unfold B; positivity
  rw [inv_mul_le_iff₀ hb]
  simpa only [sum_const,card_univ,nsmul_eq_mul,B,average,T] using
    sum_le_sum (s := univ) (fun σ _ ↦ ha (permuted f σ))

theorem expense_small : ∀ᶠ m : ℕ in Filter.atTop,
    expense m (Masking.lower m) + 5*m ≤ (m:ℝ) * Mesh.growth m / 16384 := by
  have ht := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 20⁻¹)).bound
    (by norm_num : (0:ℝ) < 1/1000000000)
  filter_upwards [Filter.Tendsto.eventually tendsto_natCast_atTop_atTop ht,Mesh.growth_large,
    Filter.eventually_ge_atTop 1] with m hh hg hm
  change ‖log m ^ (2:ℝ)‖ ≤ 1 / 1000000000 * ‖Mesh.growth m‖ at hh
  rw [Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (by linarith [hg.1] : 0 ≤ Mesh.growth m)] at hh
  have hl := log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : (Masking.lower m:ℝ) ≤ 100 * log m * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hs : log m ≤ (log m)^2 + 1 := by nlinarith [sq_nonneg (log m - 1)]
  unfold expense
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 200 + 13*log m),
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hg.1 (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hm' hl]

theorem outer_budget : ∀ᶠ m : ℕ in Filter.atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^6) → ∀ (f : Placement m h) (P : Finset (Marks m k)),
    ∀ L, expense m L + 5*m ≤ (m:ℝ) * Mesh.growth m / 16384 → (∀ p ∈ P, total p ≤ L) →
    size P (outerPart ζ (m^6) f 1 0) ≤ prob m k h * exp (-(m:ℝ)) := by
  filter_upwards [clipped_outer,relative_range,Filter.eventually_ge_atTop 2]
    with m ht hr hm k h hh hp hk ζ hz f P L he hP
  have hc := comparison_pos m k h
  have hl := (hr k h hh hp hk).1
  rw [relative,le_div_iff₀ (by positivity)] at hl
  apply (low_average (by omega) (by omega) hP hz f (ht k h hh hk ζ hz)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (exp_pos _).le)
  rw [show ∀ a b c : ℝ, 2 * (a*b)*c = (1/2*a)*(4*b*c) by intros; ring,← mul_assoc (1/2:ℝ),
    mul_assoc (1/2*comparison m k h)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (b := exp 3 * decay m * exp (expense m L))
  · unfold decay; gcongr; linarith [add_one_le_exp 3]
  rw [decay,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith [correction_lower hh hk,show (2:ℝ) ≤ m by exact_mod_cast hm]

def smallLimit (m : ℕ) := ⌊(m:ℝ) ^ (1.02:ℝ)⌋₊

theorem expense_power : ∀ᶠ m : ℕ in Filter.atTop,
    expense m (smallLimit m) + 5*m ≤ (m:ℝ) * Mesh.growth m / 16384 := by
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.03)).bound
    (by norm_num : (0:ℝ) < 1/10000000)
  have hu := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.03)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
    hu.eventually (Filter.eventually_ge_atTop 10000000),Mesh.growth_large,
    Filter.eventually_ge_atTop 1] with m hl hu hg hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  change 10000000 ≤ (m:ℝ) ^ (0.03:ℝ) at hu
  change ‖log m‖ ≤ 1/10000000 * ‖(m:ℝ) ^ (0.03:ℝ)‖ at hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hm'),
    abs_of_nonneg (by positivity)] at hl
  have hb : 200+13*log m ≤ (m:ℝ) ^ (0.03:ℝ) / 32768 := by linarith
  have hc : (smallLimit m:ℝ) ≤ (m:ℝ) ^ (1.02:ℝ) := Nat.floor_le (by positivity)
  have hd := mul_le_mul hb hc (Nat.cast_nonneg _) (by positivity)
  rw [div_mul_eq_mul_div,← rpow_add hp,show (0.03:ℝ)+1.02 = 1+20⁻¹ by norm_num,
    rpow_add hp,rpow_one,← Mesh.growth] at hd
  unfold expense
  linarith [mul_le_mul_of_nonneg_left hg.1 hp.le]

theorem low_outer : ∀ᶠ m : ℕ in Filter.atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^6) → ∀ (f : Placement m h) (P : Finset (Marks m k)),
    (∀ p ∈ P, total p ≤ smallLimit m) →
    size P (outerPart ζ (m^6) f 1 0) ≤ prob m k h * exp (-(m:ℝ)) := by
  filter_upwards [outer_budget,expense_power] with m ht he k h hh hp hk ζ hz f P
  exact ht k h hh hp hk ζ hz f P _ he

def coefficient (f : Placement m h) (z : Array m k) (c : Centre m k)
    (p : Marks m k) (y : Labels m k) :=
  (Fintype.card (BoxOrder m h) : ℂ)⁻¹ *
    ∑ σ, localRatio (permuted f σ) z (insertions (fun _ ↦ false) y c p y)

def vector (f : Placement m h) (z : Array m k) (c : Centre m k) : Tests m k :=
  fun p x ↦ ∑ y, coefficient f z c p y * response p x y

theorem free_observable (f : Placement m h) (u : Labels m k) (z : Array m k)
    (c : Centre m k) :
    observable f (fun _ ↦ false) u z c = vector f z c := by
  funext p x
  simp only [observable,vector,coefficient,pinned,Bool.false_eq_true,filter_false,
    card_empty,pow_zero,mul_one]
  rw [mul_sum]
  simp only [mul_assoc]
  rfl

def smallMarks (P : Finset (Marks m k)) := P.filter fun p ↦ total p ≤ smallLimit m

theorem closed_small (hp : ClosedDegrees P) : ClosedDegrees (smallMarks P) := by
  intro p h r hr
  obtain ⟨ha,hb⟩ := mem_filter.mp h
  have he : total r = total p :=
    sum_congr rfl fun i _ ↦ congrArg Fin.val (congrFun hr i)
  exact mem_filter.mpr ⟨hp _ ha _ hr,he.trans_le hb⟩

def DiscBound (P : Finset (Marks m k)) (f : Placement m h) (C : ℝ) :=
  ∀ z : Array m k, Disc (64*Mesh.radius m) (Mesh.cutoff m) z →
    ∃ c, size (smallMarks P) (vector f z c) ≤ C

theorem low_transfer : ∀ᶠ m : ℕ in Filter.atTop, ∀ k h, h < m → 0 < k → k+1 < m →
    ∀ (f : Placement m h) (P : Finset (Marks m k)), ClosedDegrees P →
    ∀ C, 0 ≤ C → DiscBound P f C →
    ∑ p ∈ smallMarks P, rms (read f p)^2 ≤ (26*C + exp (-(m:ℝ)))^2 := by
  filter_upwards [Mesh.growth_large,low_outer,dominates,Filter.eventually_ge_atTop 2]
    with m hg ht hd hm k h hh hp hk f P hP C hc hC
  have h0 : 0 < m := by omega
  have hz := Complex.isPrimitiveRoot_exp (m^6) (by positivity)
  let u : Labels m k := fun _ ↦ Classical.choice (words_nonempty m)
  have hw : pinWeight (fun _ ↦ false) u = 1 := by
    funext a; simp [pinWeight,pinned]
  have ho := ht k h hh hp hk _ hz f (smallMarks P) (fun _ h ↦ (mem_filter.mp h).2)
  rw [← hw] at ho
  let c (z : Array m k) :=
    if h : Disc (64*Mesh.radius m) (Mesh.cutoff m) z then Classical.choose (hC z h) else 0
  have he (z) (h : Disc (64*Mesh.radius m) (Mesh.cutoff m) z) :
      size (smallMarks P) (observable f (fun _ ↦ false) u z (c z)) ≤ C := by
    rw [free_observable,show c z = _ from dite_eq_left h]
    exact Classical.choose_spec (hC z h)
  simpa only [hw,measured_one] using observable_bound hm hg.1 hh hk hz
    (hd k h hh hp hk _ hz) (closed_small hP) f _ u c hc he (exp_pos _).le ho

end
end
end Sudoku.Rect.Stack
