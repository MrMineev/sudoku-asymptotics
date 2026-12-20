module

public import Sudoku.PinTilt

/-! # A symbol series with no constant loss in the exponent -/

namespace Sudoku.Pinning
@[expose] public section
open Network Masking Letters Finset Real
open scoped Classical
noncomputable section
variable {m b : ℕ} {z : Cell m → ℂ} {r q : Fin m → ℝ} {X : ℝ}

theorem fees_nn (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i)
    (z : Cell m → ℂ) (b n : ℕ) (i : Fin m) : 0 ≤ fees z r q b n i :=
  div_nonneg (mul_nonneg (hq i) (add_nonneg (reserve_pos _ _).le (hr i))) (by positivity)

def budget (z : Cell m → ℂ) (r q : Fin m → ℝ) (b : ℕ) :=
  ((∑ i, q i) * reserve z (1+b) + 3 * ∑ i, r i) / (10^10 * m)

theorem budget_nn (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i)
    (z : Cell m → ℂ) (b : ℕ) : 0 ≤ budget z r q b :=
  div_nonneg (add_nonneg (mul_nonneg (sum_nonneg fun i _ ↦ hq i) (reserve_pos _ _).le)
    (mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ hr i))) (by positivity)

theorem fee_sums (hm : 0 < m) (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∀ i, q i ≤ 3) (z : Cell m → ℂ) (b n : ℕ) :
    ∑ i, 16 * fees z r q b (n+1) i ≤ budget z r q b + n / 2 ∧
    ∑ i, 16 * fees z r q b (n+1) i ≤ (n+1 : ℝ) * budget z r q b := by
  have hq₀ := sum_nonneg (s := univ) fun i _ ↦ hq i
  have hr₀ := sum_nonneg (s := univ) fun i _ ↦ hr i
  have ht : ∑ i, q i ≤ 3 * m := by
    simpa [mul_comm] using sum_le_sum (s := univ) fun i _ ↦ hu i
  have hs : ∑ i, q i * r i ≤ 3 * ∑ i, r i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hu i) (hr i)
  have hd : 1 ≤ reserve z (1+b) := by
    have : 0 ≤ deviation z := by unfold deviation; positivity
    unfold reserve; push_cast; linarith
  have he : reserve z (n+1+b) = reserve z (1+b) + n := by
    unfold reserve; push_cast; ring
  simp only [fees,← mul_sum,← sum_div,mul_add,sum_add_distrib,← sum_mul,he,budget]
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hx := mul_le_mul_of_nonneg_left hd hq₀
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right ht hn]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hx hn,mul_nonneg hn hr₀,mul_nonneg hn hq₀]

private theorem geometric {S : ℝ} (n : ℕ) (hx : 0 ≤ X) (h : S ≤ X + n / 2)
    (hs : S ≤ (n+1 : ℝ) * X) :
    exp S - 1 ≤ 16^(n+1) * ((exp (2*X) - 1) * (1/2)^(n+1)) := by
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-S)) (exp_pos S).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h₁
  apply le_trans (b := (n+1 : ℝ) * X * exp (X+n/2))
  · apply le_trans (b := S * exp S) (by linarith)
    exact (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity))
  have h₂ : X * exp X ≤ exp (2*X) - 1 := by
    rw [two_mul,exp_add]
    nlinarith [add_one_le_exp X,exp_pos X]
  have hn : (n+1 : ℝ) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  have he : exp ((n:ℝ)/2) ≤ 2^n := by
    rw [div_eq_mul_one_div,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le
      (by rw [← le_log_iff_exp_le (by norm_num)]; linarith [log_two_gt_d9]) _
  rw [exp_add,show ((n:ℝ)+1)*X*(exp X*exp (n/2)) =
    (X*exp X)*(((n:ℝ)+1)*exp (n/2)) by ring,mul_left_comm ((16:ℝ)^(n+1)),← mul_pow]
  apply mul_le_mul h₂ _ (by positivity) (by linarith [mul_nonneg hx (exp_pos X).le])
  apply (mul_le_mul hn he (exp_pos _).le (by positivity)).trans
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)*2 ≤ 16*(1/2)) n).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem bill_level (hm : 0 < m) (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∀ i, q i ≤ 3) (z : Cell m → ℂ) (b n : ℕ) :
    ∑ I ∈ univ.filter (fun I : Finset (Fin m) ↦ I.card = n+1), bill z r q b I ≤
      (exp (2 * budget z r q b) - 1) * (1/2)^(n+1) := by
  let f := fun i ↦ 16 * fees z r q b (n+1) i
  have hf (i) : 0 ≤ f i := mul_nonneg (by norm_num) (fees_nn hr hq _ _ _ _)
  have hs := fee_sums hm hr hq hu z b n
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 16^(n+1))
  apply le_trans _ (geometric n (budget_nn hr hq z b) hs.1 hs.2)
  rw [le_sub_iff_add_le,mul_sum]
  apply le_trans (b := ∏ i, (1 + f i))
  · rw [prod_one_add,← add_sum_erase _ _ (show (∅ : Finset (Fin m)) ∈ univ.powerset by simp),
      prod_empty,add_comm]
    apply add_le_add le_rfl
    have sub : univ.filter (fun I : Finset (Fin m) ↦ I.card = n+1) ⊆ univ.powerset.erase ∅ := by
      intro I hI
      have hi := (mem_filter.mp hI).2
      exact mem_erase.mpr ⟨card_pos.mp (by omega) |>.ne_empty,mem_powerset.mpr (subset_univ I)⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ prod_nonneg fun i _ ↦ hf i))
    apply sum_le_sum
    intro I hi
    simp only [f,prod_mul_distrib,prod_const,bill,(mem_filter.mp hi).2,le_refl]
  rw [exp_sum]
  exact prod_le_prod₀ (fun i _ ↦ add_nonneg zero_le_one (hf i))
    fun i _ ↦ by change 1 + f i ≤ exp (f i); linarith [add_one_le_exp (f i)]

theorem bill_sum (hm : 0 < m) (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i)
    (hu : ∀ i, q i ≤ 3) (z : Cell m → ℂ) (b : ℕ) :
    ∑ I : Finset (Fin m), bill z r q b I ≤ exp (2 * budget z r q b) := by
  have h (I : Finset (Fin m)) (_ : I ∈ univ) : I.card ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using I.card_le_univ))
  rw [← sum_fiberwise_of_maps_to h,sum_range_succ',show univ.filter
    (fun I : Finset (Fin m) ↦ I.card = 0) = {∅} by ext; simp,sum_singleton,
    show bill z r q b ∅ = 1 by simp [bill],← le_sub_iff_add_le]
  apply (sum_le_sum fun n _ ↦ bill_level hm hr hq hu z b n).trans
  simp only [pow_succ,← mul_sum,← sum_mul]
  apply mul_le_of_le_one_right (sub_nonneg.mpr (one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (budget_nn hr hq z b))))
  linarith [geom_sum_mul (1/2 : ℝ) m,show 0 ≤ (1/2:ℝ)^m by positivity]

end
end
end Sudoku.Pinning
