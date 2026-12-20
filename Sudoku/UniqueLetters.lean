module

public import Sudoku.EnvelopeDecay

/-! # Gains for unique letter requests in a marked permanent -/

namespace Sudoku.Network
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {w h K : ℝ}

def solos (I : Finset (Fin m)) (v : Fin m → Fin m) :=
  I.filter fun j ↦ ∀ k ∈ I, v k = v j → k = j

def requestsPlan (I : Finset (Fin m)) (v : Fin m → Fin m) (g : Fin m → ℝ) : Plan m where
  marks := I
  link i j := j ∈ solos I v ∧ i = v j
  gain := g
  marked e := (mem_filter.mp e.1).1
  row a b := (mem_filter.mp b.1).2 _ (mem_filter.mp a.1).1 (a.2.symm.trans b.2)
  col a b := a.2.trans b.2.symm

theorem requests_cost (I : Finset (Fin m)) (v : Fin m → Fin m) (g : Fin m → ℝ)
    (C : ℝ) : (requestsPlan I v g).cost C = C^I.card * ∏ j ∈ solos I v, g j := by
  let P := requestsPlan I v g
  have he (j) : P.price C j = (if j ∈ I then C else 1) *
      (if j ∈ solos I v then g j else 1) := by
    by_cases hj : j ∈ solos I v
    · rw [Plan.price_link (P := P) (i := v j) C ⟨hj,rfl⟩,
        ite_eq_left (mem_filter.mp hj).1,ite_eq_left hj]
      rfl
    have hn (i) : ¬ P.link i j := fun e ↦ hj e.1
    rw [Plan.price_free C hn,ite_eq_right hj,mul_one]
    rfl
  change P.cost C = _
  simp only [Plan.cost,he,prod_mul_distrib,prod_ite_mem,univ_inter,prod_const]

def amplify (w : ℝ) (B : Square ℂ m) (I : Finset (Fin m)) : Square ℂ m :=
  .of fun r j ↦ (if j ∈ I then (w : ℂ) else 1) * B r j

theorem amplify_perm (w : ℝ) (B : Square ℂ m) (I : Finset (Fin m)) :
    (amplify w B I).permanent = (w : ℂ)^I.card * B.permanent := by
  simp only [Matrix.permanent,amplify,Matrix.of_apply,prod_mul_distrib,
    prod_ite_mem,univ_inter,prod_const,mul_sum]

theorem unique_bound {A B : Square ℂ m} {I : Finset (Fin m)} {v : Fin m → Fin m}
    {g : Fin m → ℝ} (hw : 0 < w) (hh : 0 < h) (hh' : h ≤ 1) (hk : 1 ≤ K)
    (hn : m ≤ K*w) (hf : I.card ≤ w*h^2) (hg : ∀ j, h ≤ g j)
    (ha : ∀ i j, ‖A i j‖ ≤ K) (hb : Replaces A B I K)
    (ho : ∀ j ∈ I, ∀ r, r ≠ v j → w * ‖B r j‖ ≤ 1)
    (hm : ∀ j ∈ solos I v, w * ‖∑ r, B r j‖ + 2*I.card ≤ K*w*g j)
    (hs : ∀ j ∈ solos I v, Plan.variation A (v j) ≤ K*w^2*g j) :
    ‖B.permanent‖ ≤ Sudoku.envelope w A * (Plan.constant K / w)^I.card *
      ∏ j ∈ solos I v, g j := by
  let P := requestsPlan I v g
  have he (j) (hj : j ∈ I) (r) : ‖amplify w B I r j‖ = w * ‖B r j‖ := by
    simp [amplify,hj,abs_of_pos hw]
  have t : P.Control A (amplify w B I) w h K 0 := by
    refine ⟨⟨hw,hh,hh',hk,hn,hf,hg⟩,ha,⟨?_,?_⟩,?_,?_,?_,?_⟩
    · intro j hj r
      change j ∉ I at hj
      simp [amplify,hj,hb.1 j hj r]
    · intro j hj
      simp only [he j hj,← mul_sum]
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (hb.2 j hj) hw.le
    · intro i j e r hr
      rw [he j (P.marked e)]
      exact ho j (P.marked e) r (fun a ↦ hr (a.trans e.2.symm))
    · intro i j e l hl hne
      rw [he l hl]
      exact ho l hl i (fun a ↦ hne ((mem_filter.mp e.1).2 l hl (a.symm.trans e.2)))
    · intro i j e
      have hj : j ∈ I := P.marked e
      simp only [amplify,Matrix.of_apply,ite_eq_left hj,← mul_sum,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,add_zero]
      exact hm j e.1
    · intro i j e
      rw [show i = v j from e.2]
      exact hs j e.1
  have hu := t.permanent
  unfold P at hu
  rw [amplify_perm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,
    requests_cost] at hu
  apply le_of_mul_le_mul_left _ (pow_pos hw I.card)
  apply hu.trans_eq
  rw [div_pow]
  field_simp

def letterGain (w : ℝ) (A B : Square ℂ m) (I : Finset (Fin m)) (v : Fin m → Fin m)
    (j : Fin m) :=
  √(I.card / w) + ‖∑ i, B i j‖ + Plan.variation A (v j) / w^2

theorem gain_floor (hw : 0 < w) (A B : Square ℂ m) (I : Finset (Fin m))
    (v : Fin m → Fin m) (j : Fin m) :
    √(I.card / w) ≤ letterGain w A B I v j := by
  unfold letterGain Plan.variation
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)

theorem gain_bound {A B : Square ℂ m} {I : Finset (Fin m)} {v : Fin m → Fin m}
    (hw : 0 < w) (hk : 2 ≤ K) (hn : m ≤ K*w) (hi : I.Nonempty)
    (hf : I.card ≤ w) (ha : ∀ i j, ‖A i j‖ ≤ K) (hb : Replaces A B I K)
    (ho : ∀ j ∈ I, ∀ r, r ≠ v j → w * ‖B r j‖ ≤ 1) :
    ‖B.permanent‖ ≤ Sudoku.envelope w A * (Plan.constant K / w)^I.card *
      ∏ j ∈ solos I v, letterGain w A B I v j := by
  have hp : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr hi)
  have h₀ : 0 < √(I.card / w) := by positivity
  have h₁ : √(I.card / w) ≤ 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by rw [one_pow,div_le_iff₀ hw,one_mul]; exact hf⟩
  have he : w * √(I.card / w)^2 = I.card := by
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hw.ne']
  apply unique_bound hw h₀ h₁ (by linarith : 1 ≤ K) hn he.ge (gain_floor hw A B I v) ha hb ho
  · intro j _
    have hu := mul_le_mul_of_nonneg_left (pow_le_of_le_one h₀.le h₁
      (by decide : (2 : ℕ) ≠ 0)) hw.le
    rw [he] at hu
    have hv : 0 ≤ Plan.variation A (v j) / w^2 := by unfold Plan.variation; positivity
    have hg := h₀.trans_le (gain_floor hw A B I v j)
    have ht := mul_le_mul_of_nonneg_right hk (mul_pos hw hg).le
    unfold letterGain at ht ⊢
    linarith [mul_nonneg hw.le hv,mul_nonneg hw.le (norm_nonneg (∑ i, B i j))]
  · intro j _
    have hg := h₀.trans_le (gain_floor hw A B I v j)
    have hu : Plan.variation A (v j) / w^2 ≤ letterGain w A B I v j :=
      le_add_of_nonneg_left (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < w^2)] at hu
    apply hu.trans
    rw [mul_comm (letterGain _ _ _ _ _ _)]
    gcongr
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)

end
end
end Sudoku.Network
