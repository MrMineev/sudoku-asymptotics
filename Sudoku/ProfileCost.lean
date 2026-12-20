module

public import Sudoku.ProfilePair
import Mathlib.Tactic.FieldSimp

/-! # A weighted diagonal estimate for a symmetrized tensor pairing -/

namespace Sudoku.Compression
@[expose] public section
open Mesh Finset Equiv Real
open scoped Classical
noncomputable section
variable {m : ℕ} {δ t : ℝ}

def toll (δ : ℝ) := (3 / δ) / (1 - exp (-δ))

def fee (δ t : ℝ) (k : ℕ) :=
  ((k.factorial : ℝ) / (k:ℝ)^k) * t^k * exp ((k:ℝ)*(1-2*δ))

theorem fee_nonneg (ht : 0 ≤ t) (δ : ℝ) (k : ℕ) : 0 ≤ fee δ t k := by
  unfold fee
  positivity

theorem fee_bound (hd : 0 < δ) (ht : 0 ≤ t) (ht' : t ≤ 1) (k : ℕ) (hk : 0 < k) :
    fee δ t k ≤ 3 / δ * t * exp (-δ)^k := by
  have hm := mass_lower hk
  rw [Mesh.mass,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,
    ← mul_div_assoc,← exp_nat_mul,mul_one] at hm
  have he : ((k.factorial : ℝ) / (k:ℝ)^k) * exp k ≤ 3 * k := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hm
    exact hm
  have hr : 3 * k ≤ 3 / δ * exp (k * δ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith [add_one_le_exp (k * δ)]
  have hp : t^k ≤ t := by simpa using pow_le_pow_of_le_one ht ht' hk
  rw [fee,show (k:ℝ)*(1-2*δ) = k + k*(-δ) + k*(-δ) by ring,exp_add,exp_add,
    ← exp_nat_mul]
  calc
    _ = ((k.factorial : ℝ) / (k:ℝ)^k * exp k) * t^k * exp (k*(-δ)) * exp (k*(-δ)) := by ring
    _ ≤ 3 / δ * exp (k * δ) * t * exp (k*(-δ)) * exp (k*(-δ)) := by
      gcongr ?_ * ?_ * _ * _
      exact he.trans hr
    _ = _ := by rw [mul_neg,exp_neg]; field_simp

theorem fee_sum (hd : 0 < δ) (ht : 0 ≤ t) (ht' : t ≤ 1) (m : ℕ) :
    ∑ i : Fin (m+1), fee δ t i.val ≤ exp (toll δ * t) := by
  have hu : exp (-δ) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hg : ∑ i : Fin m, exp (-δ)^i.val ≤ 1 / (1-exp (-δ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ exp (-δ)^i),le_div_iff₀ (by linarith),
      geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  rw [Fin.sum_univ_succ,show fee δ t (0 : Fin (m+1)).val = 1 by simp [fee],add_comm]
  refine le_trans (add_le_add_left ?_ _) (add_one_le_exp _)
  calc
    _ ≤ ∑ i : Fin m, 3 / δ * t * exp (-δ)^i.val := by
      apply sum_le_sum
      intro i _
      apply (fee_bound hd ht ht' _ (Nat.succ_pos _)).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (exp_pos _).le hu.le
        (Nat.le_succ _)) (by positivity)
    _ ≤ toll δ * t := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 3 / δ * t)).trans_eq
        (by unfold toll; ring)

def radius (p : Profile m) (i : Fin m) := √((p i).val : ℝ)

theorem radius_prod (p : Profile m) (t : Fin m → ℝ) :
    (∏ i, radius p i ^ (p i).val) * (∏ i, (radius p i / t i) ^ (p i).val) =
    ∏ i, ((p i).val : ℝ) ^ (p i).val / t i ^ (p i).val := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [radius,div_pow,← mul_div_assoc,← mul_pow,mul_self_sqrt (by positivity)]

theorem pair_term (f g : Tuple m → ℂ) (p : Profile m) (t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z, ∑ i, ‖z i‖^2 = (m:ℝ) → ‖evaluate f z‖ ≤ 1)
    (hg : ∀ z, ∑ i, (t i * ‖z i‖)^2 = (m:ℝ) → ‖evaluate g z‖ ≤ B) :
    ‖(∏ i, ((p i).val.factorial : ℂ)) * coeff f p * coeff g p‖ ≤
      B * exp ((m:ℝ)*(2*δ-1)) * ∏ i, fee δ (t i) (p i).val := by
  have hn (i) : 0 ≤ t i := (ht i).le
  by_cases hp : ∑ i, (p i).val = m
  case neg =>
    have hz : coeff f p = 0 := sum_eq_zero fun x hx ↦
      (hp ((mem_filter.mp hx).2 ▸ counts_sum x)).elim
    rw [hz,mul_zero,zero_mul,norm_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ fee_nonneg (hn i) _ _)
  have hr : ∑ i, radius p i ^ 2 = (m:ℝ) := by
    simp only [radius,sq_sqrt (Nat.cast_nonneg _),← Nat.cast_sum,hp]
  have ha := coeff_bound f p (radius p) (fun i ↦ sqrt_nonneg _) (B := 1)
    fun z hz ↦ hf z (by simp_rw [hz]; exact hr)
  have hb := coeff_bound g p (fun i ↦ radius p i / t i)
    (fun i ↦ div_nonneg (sqrt_nonneg _) (hn i)) (B := B)
    fun z hz ↦ hg z (by simp_rw [hz,fun i ↦ mul_div_cancel₀ _ (ht i).ne']; exact hr)
  have h := mul_le_mul ha hb (mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ ↦
    pow_nonneg (div_nonneg (sqrt_nonneg _) (hn i)) _)) zero_le_one
  rw [one_mul,mul_mul_mul_comm,radius_prod p t] at h
  have hd (i) : 0 < ((p i).val:ℝ) ^ (p i).val := by
    cases Nat.eq_zero_or_pos (p i).val with
    | inl he => simp [he]
    | inr he => positivity
  let R := ∏ i, ((p i).val:ℝ) ^ (p i).val / t i ^ (p i).val
  have hR : 0 < R := prod_pos fun i _ ↦ div_pos (hd i) (pow_pos (ht i) _)
  have hh := (le_div_iff₀ hR).mpr h
  rw [norm_mul,norm_mul,norm_prod,mul_assoc]
  simp only [Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ ∏ i, ((p i).val.factorial:ℝ))).trans_eq
  have he : (∏ i, exp (((p i).val:ℝ)*(1-2*δ))) = (exp ((m:ℝ)*(2*δ-1)))⁻¹ := by
    rw [← exp_sum,← sum_mul,← Nat.cast_sum,hp,← exp_neg]
    congr 1
    ring
  simp only [R,fee,prod_mul_distrib,prod_div_distrib,he]
  have ht' : 0 < ∏ i, t i ^ (p i).val := prod_pos fun i _ ↦ pow_pos (ht i) _
  have hd' := prod_pos (s := univ) fun i _ ↦ hd i
  field_simp

theorem diagonal_bound (hd : 0 < δ) (f g : Tuple m → ℂ) (t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (hu : ∀ i, t i ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z, ∑ i, ‖z i‖^2 = (m:ℝ) → ‖evaluate f z‖ ≤ 1)
    (hg : ∀ z, ∑ i, (t i * ‖z i‖)^2 = (m:ℝ) → ‖evaluate g z‖ ≤ B) :
    ‖∑ σ : Perm (Fin m), ∑ x, f x * g (x ∘ σ)‖ ≤
      B * exp ((m:ℝ)*(2*δ-1) + toll δ * ∑ i, t i) := by
  rw [pair_coeff,exp_add,← mul_assoc]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun p _ ↦ pair_term (δ := δ) f g p t ht hB hf hg).trans
  rw [← mul_sum,← Fintype.prod_sum (fun i (j : Fin (m+1)) ↦ fee δ (t i) j.val),
    mul_sum _ _ (toll δ),exp_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prod_le_prod₀ (fun i _ ↦ sum_nonneg fun j _ ↦ fee_nonneg (ht i).le _ _)
    fun i _ ↦ fee_sum hd (ht i).le (hu i) m

end
end
end Sudoku.Compression
