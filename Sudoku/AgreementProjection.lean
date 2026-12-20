module

public import Sudoku.AgreementBound

/-! # Top-degree projection of centred requests -/

namespace Sudoku.Network.Agreement
@[expose] public section
open Finset SymbolAction Letters Matrix
open scoped Classical
noncomputable section
variable {m : ℕ} {S T : Positions m}

theorem transition_commutes (S : Positions m) :
    transition m * marked S = marked S * transition m := by
  have he : Equivariant (transition m) := kernel_act
  have hf (t : ℕ) : transition m * frame m t = frame m t * transition m := by
    rw [frame,Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun T _ ↦ (he.comm T).symm
  rw [marked,← Matrix.mul_assoc,← he.comm,Matrix.mul_assoc,commute_layer hf,Matrix.mul_assoc]

theorem transition_local (S : Positions m) (x : X m) {y z : X m}
    (h : ∀ i ∈ S, y.val i = z.val i) :
    (marked S * transition m) x y = (marked S * transition m) x z := by
  have he : (transition m)ᵀ = transition m := by ext a b; exact K_symm b a
  have ht : (marked S * transition m)ᵀ = marked S * transition m := by
    rw [transpose_mul,he,marked_symm,transition_commutes]
  rw [← ht,transpose_apply,transpose_apply,marked,Matrix.mul_assoc]
  exact project_local _ (fun w ↦ (layer m S.card * transition m) w x) h

theorem lower_zero (h : T ⊂ S) (w : Word m) :
    marked S *ᵥ request T w = 0 := by
  rw [marked,← mulVec_mulVec,layer_annihilates (card_lt_card h) (positions_le S),mulVec_zero]
  intro σ hσ y
  apply prod_congr rfl
  intro i hi
  have he : (act σ y).val i = y.val i := congrArg y.val (mem_fixing.mp hσ i hi)
  rw [he]

theorem request_sum (d : Fin m) (S : Positions m) (y z : X m) :
    ∑ T ∈ S.powerset, request T (trim d S y) z =
      if z ∈ copies S y then (m : ℝ)^S.card else 0 := by
  have he (i) (hi : i ∈ S) : g (z.val i) (trim d S y i) + 1 =
      if y.val i = z.val i then (m : ℝ) else 0 := by
    simp [g,trim,hi,eq_comm,apply_ite (Nat.cast : ℕ → ℝ)]
  have hu := prod_congr (s₁ := S) rfl he
  simp only [prod_add,prod_const_one,mul_one,prod_ite_zero,prod_const] at hu
  simpa only [request,copies,mem_filter,mem_univ,true_and] using hu

def projected (S : Positions m) (x : X m) (w : Word m) :=
  (marked S *ᵥ fun y ↦ response S y w) x

theorem projected_trim (d : Fin m) (S : Positions m) (x y : X m) :
    projected S x (trim d S y) =
      (copies S y).card * ((marked S * transition m) x y * (m : ℝ)^S.card) := by
  have he : (marked S * transition m) *ᵥ (∑ T ∈ S.powerset, request T (trim d S y)) =
      (marked S * transition m) *ᵥ request S (trim d S y) := by
    rw [mulVec_sum]
    apply sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl S))
    intro T ht hn
    rw [← transition_commutes,← mulVec_mulVec,lower_zero
      (ssubset_of_subset_of_ne (mem_powerset.mp ht) hn),mulVec_zero]
  change (marked S *ᵥ (transition m *ᵥ request S (trim d S y))) x = _
  rw [mulVec_mulVec,← he,mulVec,dotProduct]
  simp only [Finset.sum_apply,request_sum,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,
    univ_inter]
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro z hz
  rw [transition_local S x (mem_filter.mp hz).2]

theorem projection_le (S : Positions m) (v : X m → ℝ) :
    ∑ x, (marked S *ᵥ v) x ^ 2 ≤ ∑ x, v x ^ 2 := by
  let u := marked S *ᵥ v
  have he : u ⬝ᵥ u = v ⬝ᵥ u := by
    unfold u
    conv_lhs => lhs; rw [← marked_symm S,mulVec_transpose]
    rw [← dotProduct_mulVec,mulVec_mulVec,marked_idem]
  have hu : ∑ x, u x ^ 2 = ∑ x, v x * u x := by simpa only [sq,dotProduct] using he
  have hp : 0 ≤ ∑ x, (v x)^2 - 2 * ∑ x, v x * u x + ∑ x, (u x)^2 := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_nonneg fun x _ ↦ by nlinarith [sq_nonneg (v x - u x)]
  change ∑ x, u x ^ 2 ≤ _
  linarith

theorem projected_squares (d : Fin m) (S : Positions m) :
    ∑ x, ∑ w ∈ cube d S, projected S x w ^ 2 ≤ (m : ℝ)^S.card * mass S := by
  rw [mass,mul_sum]
  simp_rw [← response_square d]
  rw [sum_comm,sum_comm (f := fun x w ↦ response S x w ^ 2)]
  exact sum_le_sum fun w _ ↦ projection_le S (fun x ↦ response S x w)

theorem projected_row (d : Fin m) (S : Positions m) (x : X m) :
    Fintype.card (X m) * (m : ℝ)^S.card * ∑ y, ((marked S * transition m) x y)^2 ≤
      Real.exp 1 ^ S.card * ∑ w ∈ cube d S, projected S x w ^ 2 := by
  rw [← sum_fiberwise univ (trim d S)]
  have he : ∀ w ∈ univ, w ∉ cube d S →
      ∑ y ∈ inputs d S w, ((marked S * transition m) x y)^2 = 0 := by
    intro w _ hw
    apply sum_eq_zero
    intro y hy
    apply (hw _).elim
    rw [← (mem_filter.mp hy).2]
    simp only [cube,mem_filter,mem_univ,true_and]
    intro t ht
    simp [trim,ht]
  change _ * (∑ w, ∑ y ∈ inputs d S w, ((marked S * transition m) x y)^2) ≤ _
  rw [← sum_subset (subset_univ (cube d S)) he,mul_sum,mul_sum]
  apply sum_le_sum
  intro w _
  by_cases h : (inputs d S w).Nonempty
  · obtain ⟨y,hy⟩ := h
    rw [← (mem_filter.mp hy).2,trim_inputs,projected_trim]
    have hu : ∑ z ∈ copies S y, ((marked S * transition m) x z)^2 =
        ∑ _z ∈ copies S y, ((marked S * transition m) x y)^2 :=
      sum_congr rfl fun z hz ↦ by rw [transition_local S x (mem_filter.mp hz).2]
    rw [hu,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (copies_lower (Fin.pos d) S y) (pow_nonneg (Nat.cast_nonneg _) _)) (by positivity)).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty,mul_zero]
  positivity

theorem projected_bound (d : Fin m) (S : Positions m) :
    projectedNorm S ^ 2 ≤
      (3 * Real.exp 1 ^ 2 * Real.sqrt S.card / m)^S.card := by
  have := words_nonempty m
  have := Fin.pos d
  apply le_of_mul_le_mul_left _ (show 0 < Fintype.card (X m) * (m : ℝ)^S.card by positivity)
  rw [projectedNorm,Real.sq_sqrt (by positivity),mul_sum]
  apply (sum_le_sum fun x _ ↦ projected_row d S x).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (projected_squares d S) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mass_bound d S)
    (by positivity)) (by positivity)).trans
  rw [show 3 * Real.exp 1 ^ 2 * Real.sqrt S.card / m =
    Real.exp 1 * (3 * Real.exp 1 * Real.sqrt S.card / m) by ring,mul_pow (Real.exp 1)]
  exact le_of_eq (by ring)

end
end
end Sudoku.Network.Agreement

namespace Sudoku.Network.Letters
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ}

def rowWeight (m t : ℕ) := √(3 * exp 1 ^ 2 * √t / m) ^ t

theorem row_cost_explicit (d : Fin m) (p : Mask m) :
    rowCost d p ≤ (m * exp 1)^markCount p * ∏ i, rowWeight m (p i).card := by
  apply (row_cost_bound d p).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply prod_le_prod₀ (fun _ _ ↦ sqrt_nonneg _)
  intro i _
  apply le_of_sq_le_sq _ (by unfold rowWeight; positivity)
  rw [rowWeight,← pow_mul,mul_comm _ 2,pow_mul,sq_sqrt
    (show 0 ≤ 3 * exp 1 ^ 2 * √(p i).card / m by positivity)]
  exact Agreement.projected_bound d (p i)

theorem frequency_explicit {δ : ℝ} {z : Cell m → ℂ}
    (hm : 2 ≤ m) (hz : ∀ e, ‖z e‖ = 1)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hp : m.factorial * δ ≤ ‖(permMatrix z).permanent‖)
    (p : Mask m) :
    outputEnergy (atFrequency z (marginal z)) p ≤ if Paired p then
      (‖(permMatrix z).permanent‖ ^ (m^2)) ^ 2 *
      (letterCost δ ^ 2 * exp 1 / m)^markCount p *
      (∏ s, (4 * budget δ z (active p s).card)^(active p s).card) *
      ∏ i, rowWeight m (p i).card
      else 0 := by
  let d : Fin m := ⟨0,by omega⟩
  apply (frequency_energy hm hz hδ h₁ hp d p).trans
  split
  · have hb (a : ℕ) : 0 ≤ budget δ z a := by
      unfold budget letterBudget centreScale deviation
      positivity
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (row_cost_explicit d p)
      (prod_nonneg fun s _ ↦ pow_nonneg (mul_nonneg (by norm_num) (hb _)) _)) (sq_nonneg _)).trans
    have he : letterCost δ ^ 2 * exp 1 / m = (letterCost δ / m)^2 * (m * exp 1) := by
      have := Fin.pos d
      field_simp
    rw [he,mul_pow (_ ^ 2),← pow_mul (letterCost δ / m) 2,mul_comm 2 (markCount p),pow_mul]
    exact le_of_eq (by ring)
  · exact le_rfl

end
end
end Sudoku.Network.Letters
