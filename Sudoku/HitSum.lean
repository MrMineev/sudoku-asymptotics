module

public import Sudoku.LetterPlan

/-! # Accounting for the second deletion in the singleton expansion -/

namespace Sudoku.Network.Plan
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {w h K g : ℝ} {P : Plan n}

structure Scale (P : Plan n) (w h K : ℝ) : Prop where
  pos : 0 < w
  low : 0 < h
  high : h ≤ 1
  large : 1 ≤ K
  size : n ≤ K*w
  few : P.marks.card ≤ w*h^2
  floor : ∀ j, h ≤ P.gain j

theorem fee_sum (s : P.Scale w h K) (j : Fin n) (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, P.Hit i j → f i ≤ 2*K) :
    ∑ i, f i * P.fee h i j ≤ (∑ i, f i) + 2*K*w*h := by
  have hw := s.pos
  have hh := s.low
  have hk : 0 < K := by linarith [s.large]
  have he (i) : f i * P.fee h i j ≤ f i + if P.Hit i j then 2*K/h else 0 := by
    unfold fee
    split
    · rename_i hi
      rw [← div_eq_mul_one_div]
      exact (div_le_div_of_nonneg_right (hb i hi) hh.le).trans (le_add_of_nonneg_left (hf i))
    · simp
  apply (sum_le_sum (s := univ) fun i _ ↦ he i).trans
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  have hc : (P.hits j).card ≤ w*h^2 := (Nat.cast_le.mpr (P.hit_count j)).trans s.few
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*K/h)).trans_eq
    (by field_simp)

theorem variation_sum (s : P.Scale w h K) (hg : h ≤ g)
    (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (hb : ∀ i j, P.Hit i j → f i j ≤ 2*K)
    (hm : ∀ j ∈ P.marks, ∑ i, f i j ≤ 2*K*w)
    (hu : ∑ j ∈ P.marksᶜ, ∑ i, f i j ≤ K*w^2*g) :
    ∑ i, ∑ j, f i j * (P.fee h i j / P.rate h j) ≤ 7*K^2*w^2*g := by
  have hw := s.pos
  have hh := s.low
  have hk : 0 < K := by linarith [s.large]
  have hg' := hh.trans_le hg
  let F (j : Fin n) := ∑ i, f i j * (P.fee h i j / P.rate h j)
  have he (j) : F j ≤ ((∑ i, f i j) + 2*K*w*h) / P.rate h j := by
    simp only [F,← mul_div_assoc,← sum_div]
    exact div_le_div_of_nonneg_right (fee_sum s j (fun i ↦ f i j) (fun i ↦ hf i j)
      (fun i ↦ hb i j)) (P.rate_pos hh j).le
  have ha : ∑ j ∈ P.marks, F j ≤ 4*K*w^2*g := by
    have h1 (j) (hj : j ∈ P.marks) : F j ≤ 4*K*w/h := by
      apply (he j).trans
      rw [rate,ite_eq_left hj]
      apply div_le_div_of_nonneg_right _ hh.le
      linarith [hm j hj,mul_le_of_le_one_right (by positivity : 0 ≤ 2*K*w) s.high]
    apply (sum_le_sum h1).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right s.few (by positivity : 0 ≤ 4*K*w/h)).trans
    calc
      _ = 4*K*w^2*h := by field_simp
      _ ≤ _ := by gcongr
  have hc : ∑ j ∈ P.marksᶜ, F j ≤ K*w^2*g + 2*K^2*w^2*g := by
    have h1 (j) (hj : j ∈ P.marksᶜ) : F j ≤ (∑ i, f i j) + 2*K*w*h := by
      simpa [rate,mem_compl.mp hj] using he j
    apply (sum_le_sum h1).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    apply add_le_add hu
    have hn : (P.marksᶜ.card : ℝ) ≤ K*w :=
      le_trans (Nat.cast_le.mpr (by simpa using P.marksᶜ.card_le_univ)) s.size
    calc
      _ ≤ (K*w) * (2*K*w*g) := by gcongr
      _ = _ := by ring
  rw [sum_comm,← sum_add_sum_compl P.marks F]
  apply (add_le_add ha hc).trans
  have ht := mul_le_mul_of_nonneg_right s.large (by positivity : 0 ≤ K*w^2*g)
  linarith

end
end
end Sudoku.Network.Plan
