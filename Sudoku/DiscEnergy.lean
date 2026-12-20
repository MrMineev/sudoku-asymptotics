module

public import Sudoku.ObservableDisc
public import Sudoku.DiscPair

/-! # Remove one replica, leaving the other available for ordered contractions -/

namespace Sudoku.Network.Disc
@[expose] public section
open Finset Real Letters
open SymbolAction (Positions)
open Masking (observable)
open scoped Classical BigOperators ComplexConjugate
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ}

def coefficient (z : Cell m → ℂ) (p : Mask m) (x : Labels m) :=
  ∏ s, centredRatio z (active p s) (requests x s)

theorem gram (z : Cell m → ℂ) (p : Mask m) :
    outputEnergy (observable z) p ≤
      ∑ u, ∑ v, ‖coefficient z p u‖ * ‖coefficient z p v‖ *
        ∏ i, |rowGram (p i) (u i) (v i)| := by
  let a := coefficient z p
  have he (x : Labels m) : (↑(‖observable z p x‖^2) : ℂ) =
      ∑ u, ∑ v, a u * conj (a v) * (response p x u * conj (response p x v)) := by
    change (↑(‖∑ u, a u * response p x u‖^2) : ℂ) = _
    rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [map_mul,mul_mul_mul_comm]
  have hcast (f : Labels m → ℝ) : (↑(𝔼 x, f x) : ℂ) = 𝔼 x, (f x : ℂ) := by
    simp [expect_univ,NNRat.smul_def]
  apply le_trans (Real.le_norm_self _)
  rw [← Complex.norm_real,outputEnergy,hcast]
  simp_rw [he,expect_sum_comm,← mul_expect,response_gram]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u _
  apply (norm_sum_le _ _).trans
  simp [a,norm_prod]

def tickets (z : Cell m → ℂ) (p : Mask m) (s : Symbol m) := prize z (active p s).card
def fee (m a : ℕ) := (2 * √(reserve m a))^a
def fees (p : Mask m) := ∏ s, fee m (active p s).card
def leg (d : Fin m) (S : Positions m) (u : Word m) :=
  √(∑ v, (grouped d S u v)^2)
def remainingSum (z : Cell m → ℂ) (d : Fin m) (p : Mask m) :=
  ∑ u, factors p (tickets z p) u * ∏ i, leg d (p i) (u i)

theorem fees_nn (p : Mask m) : 0 ≤ fees p :=
  prod_nonneg fun _ _ ↦ by unfold fee; positivity

theorem Good.contract (h : Good z) (d : Fin m) (p : Mask m)
    (R : Letters.Rows (Symbol m) m) (hr : ∀ i u, 0 ≤ R i u)
    (hs : ∀ i u, R i u ≠ 0 → ∀ s ∉ p i, u s = d) :
    ∑ u, factors p (tickets z p) u * (∏ i, R i (u i)) ≤
      fees p * ∏ i, √(∑ u, (R i u)^2) := by
  have hp : Supported d (active p) univ R := by
    intro s _ i hi u hu
    by_contra hn
    exact hu (hs i u hn s fun e ↦ hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  rw [← (Equiv.piComm (fun (_ : Fin m) (_ : Symbol m) ↦ Fin m)).symm.sum_comp]
  exact tensor (f := tickets z p) (B := fun s ↦ reserve m (active p s).card)
    (fun _ ↦ prize_nn _ _) hr hp (fun _ ↦ h.squares _)

theorem Good.single (h : Good z) (d : Fin m) (p : Mask m) :
    remainingSum z d p ≤ fees p * Letters.rowCost d p := by
  apply le_trans (h.contract d p (fun i ↦ leg d (p i)) (fun _ _ ↦ sqrt_nonneg _) ?_)
  · simp only [leg,Letters.rowCost,hs,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact le_rfl
  intro i u hu s hs
  by_contra hn
  apply hu
  have he (v) : grouped d (p i) u v = 0 :=
    not_ne_iff.mp fun hv ↦ hn ((grouped_pinned d p i u v hv s hs).1)
  simp [leg,he]

theorem Good.coeff (h : Good z) (d : Fin m) (p : Mask m) (x : Labels m) :
    ‖coefficient z p x‖ ≤ (NearDisc.cost / m)^markCount p *
      factors p (tickets z p) (Letters.restrict d p x) := by
  rw [coefficient,norm_prod]
  apply (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ h.estimate (active p s)
    (requests x s)).trans
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,sum_active]
  apply le_of_eq
  congr 1
  apply prod_congr rfl
  intro s _
  apply solo_local
  intro i hi
  simp [Letters.restrict,trim,requests,(mem_filter.mp hi).2]

theorem Good.one_copy (h : Good z) (d : Fin m) (p : Mask m) :
    outputEnergy (observable z) p ≤
      ((NearDisc.cost / m)^markCount p)^2 * (fees p * remainingSum z d p) := by
  let f := factors p (tickets z p)
  have hf (u) : 0 ≤ f u := prod_nonneg fun s _ ↦ solo_nonneg (prize_nn _ _) _ _
  have he : ∑ u, ∑ v, f u * f v * (∏ i, grouped d (p i) (u i) (v i)) ≤
      fees p * remainingSum z d p := by
    rw [remainingSum,mul_sum]
    apply sum_le_sum
    intro u _
    simp only [mul_assoc,← mul_sum]
    rw [mul_left_comm (fees p)]
    apply mul_le_mul_of_nonneg_left _ (hf u)
    exact h.contract d p (fun i ↦ grouped d (p i) (u i)) (fun i ↦ grouped_nn _ _ _)
      (fun i v hv s hs ↦ (grouped_pinned d p i _ v hv s hs).2)
  rw [← grouped_sum d p (fun u v ↦ f u * f v)] at he
  apply (gram z p).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  simp only [mul_sum]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (h.coeff d p u) (h.coeff d p v)
    (norm_nonneg _) ((norm_nonneg _).trans (h.coeff d p u)))
    (prod_nonneg fun _ _ ↦ abs_nonneg _)).trans
  exact le_of_eq (by unfold f; ring)

def column (m a : ℕ) : ℝ := if a = 1 then 0 else (4 * reserve m a)^a

def price (m : ℕ) := NearDisc.cost^2 * exp 1 / m

def majorant (p : Mask m) :=
  price m ^ markCount p * Masking.weight (Masking.rows m) (column m) p

theorem column_nn (m a : ℕ) : 0 ≤ column m a := by
  have ht : 0 ≤ reserve m a := by unfold reserve; split <;> positivity
  unfold column
  split <;> positivity

theorem majorant_nn (p : Mask m) : 0 ≤ majorant p :=
  mul_nonneg (by unfold price; positivity) (mul_nonneg
    (prod_nonneg fun _ _ ↦ Masking.rows_nn _ _) (prod_nonneg fun _ _ ↦ column_nn _ _))

theorem Good.discount (h : Good z) (d : Fin m) (p : Mask m) {D : ℝ} (hd : 0 ≤ D)
    (hD : remainingSum z d p ≤ D * (fees p * Letters.rowCost d p)) :
    outputEnergy (observable z) p ≤ D * majorant p := by
  have hn := mul_nonneg hd (majorant_nn p)
  by_cases hr : ∀ i, (p i).card ≠ 1
  · by_cases hc : Paired p
    · have hf : fees p * fees p = ∏ s, column m (active p s).card := by
        rw [fees,← prod_mul_distrib]
        apply prod_congr rfl
        intro s _
        have hb : 0 ≤ reserve m (active p s).card :=
          le_trans (by positivity) (h.squares _)
        rw [fee,← mul_pow,← sq,mul_pow,sq_sqrt hb,column,ite_eq_right (hc s)]
        norm_num
      have hp : price m = (NearDisc.cost / m)^2 * (m * exp 1) := by
        have := Fin.pos d
        unfold price
        field_simp
      have hs := fees_nn p
      apply (h.one_copy d p).trans
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hD.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (row_cost_explicit d p) hs) hd)) hs) (sq_nonneg _)).trans_eq
      simp only [majorant,Masking.weight,Masking.rows,hr,ite_false,← hf,hp,mul_pow (_ ^ 2),
        ← pow_mul (NearDisc.cost / m) 2,mul_comm 2 (markCount p),pow_mul]
      ring
    obtain ⟨s,hs⟩ := not_forall.mp hc
    have he (x : Labels m) : coefficient z p x = 0 :=
      prod_eq_zero (mem_univ s) (by rw [centredRatio,marginal_single h.near.nonzero
        (not_ne_iff.mp hs),zero_div])
    apply (gram z p).trans
    simpa [he] using hn
  push Not at hr
  obtain ⟨i,hi⟩ := hr
  have he (x y : Labels m) : response p x y = 0 :=
    prod_eq_zero (mem_univ i) (by simp [component_singleton hi])
  simpa [outputEnergy,observable,he] using hn

theorem Good.energy (h : Good z) (p : Mask m) :
    outputEnergy (observable z) p ≤ majorant p := by
  let d : Fin m := ⟨0,lt_of_lt_of_le (by decide) h.near.dim⟩
  simpa only [one_mul] using h.discount d p zero_le_one (by rw [one_mul]; exact h.single _ _)

end
end
end Sudoku.Network.Disc
