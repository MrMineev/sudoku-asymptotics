module

public import Sudoku.ForcedMinor

/-! # Unique-letter savings on a square with forbidden letters -/

namespace Sudoku.Pinning
@[expose] public section
open Network Finset Real
open scoped Classical
noncomputable section
variable {m : ℕ} {z : Cell m → ℂ} {c : Centres m} {E : ℝ}
  {I H : Finset (Fin m)} {u v : Fin m → Fin m}

def gain (z : Cell m → ℂ) (c : Centres m) (n : ℕ) (F : Finset (Fin m))
    (j y : Fin m) := letterFactor 10 z c n j y + if y ∈ F then 1 else 0

theorem gain_leaves (z : Cell m → ℂ) (c : Centres m) (n : ℕ) (F : Finset (Fin m))
    (j y : Fin m) :
    √(n / (m / (10:ℝ))) + ‖residual z c j y‖ +
      Plan.variation (permMatrix z) y / (m / (10:ℝ))^2 ≤ gain z c n F j y := by
  unfold gain letterFactor
  exact le_add_of_nonneg_right (by split <;> norm_num)

theorem floor_gain (z : Cell m → ℂ) (c : Centres m) (n : ℕ) (F : Finset (Fin m))
    (j y : Fin m) : √(n / (m / (10:ℝ))) ≤ gain z c n F j y :=
  le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _))
    (by unfold Plan.variation; positivity)) (gain_leaves z c n F j y)

theorem marked_pins (hz : ∀ e, ‖z e‖ = 1) (c : Centres m)
    (hd : Disjoint H I) (u v : Fin m → Fin m) (w : ℝ) :
    let g := fun j ↦ gain z c (I.card + H.card) (H.image u) j (v j)
    let B := amplify w (markedMatrix z c I v) I
    Pins (requestsPlan I v g) B (force H u B) H := by
  intro g B
  have he (j) (hj : j ∈ H) (i) :
      force H u B i j = if i = u j then z (j,i) else 0 := by
    simp [force,B,amplify,markedMatrix,hj,disjoint_left.mp hd hj]
  refine ⟨fun j hj i ↦ by simp [force,hj],fun _ hj ↦ disjoint_left.mp hd hj,?_,?_⟩
  · intro j hj
    simp [he j hj,apply_ite norm,hz]
  intro j hj i hi l e
  have hu : i = u j := by by_contra h; simp [he j hj,h] at hi
  have hv : v l ∈ H.image u := mem_image.mpr ⟨j,hj,hu.symm.trans e.2⟩
  change 1 ≤ gain _ _ _ _ _ (v l)
  simp only [gain,ite_eq_left hv]
  exact le_add_of_nonneg_left (by unfold letterFactor Plan.variation; positivity)

theorem forced_letters (hm : 0 < m) (hz : ∀ e, ‖z e‖ = 1)
    (hc : ∀ i j, m * ‖c i j‖ ≤ 10) (hd : Disjoint H I)
    (he : MinorBound (m/10) E (permMatrix z) H) (hE : 0 ≤ E)
    (u v : Fin m → Fin m) :
    ‖(force H u (markedMatrix z c I v)).permanent‖ ≤
      E * (10 * Plan.constant 11 / m)^I.card *
        ∏ j ∈ solos I v, gain z c (I.card + H.card) (H.image u) j (v j) := by
  let w := (m:ℝ) / 10
  have hw : 0 < w := by unfold w; positivity
  let a := I.card + H.card
  let h := √((a:ℝ)/w)
  let g := fun j ↦ gain z c a (H.image u) j (v j)
  let P := requestsPlan I v g
  let B := markedMatrix z c I v
  let D := amplify w B I
  have hf (j) : h ≤ P.gain j := floor_gain z c a (H.image u) j (v j)
  have hr := marked_replaces hz hc I v
  have hn (j) (hj : j ∈ I) (r) : ‖D r j‖ = w * ‖B r j‖ := by
    simp [D,amplify,hj,abs_of_pos hw]
  have hb : Replaces (permMatrix z) D P.marks (11*w) := by
    constructor
    · intro j hj r
      change j ∉ I at hj
      simp [D,amplify,hj,B,hr.1 j hj r]
    intro j hj
    simp only [hn j hj,← mul_sum]
    rw [mul_comm 11]
    exact mul_le_mul_of_nonneg_left ((hr.2 j hj).trans (by norm_num)) hw.le
  have hp := marked_pins hz c hd u v w
  by_cases ha : a = 0
  · have hi : I = ∅ := card_eq_zero.mp (by unfold a at ha; omega)
    have hh : H = ∅ := card_eq_zero.mp (by unfold a at ha; omega)
    have ht : envelope w (permMatrix z) ≤ E :=
      he m (by simp [hh]) (Function.Embedding.refl _) (Function.Embedding.refl _) (by simp [hh])
    have hu : force ∅ u (permMatrix z) = permMatrix z := by ext; simp [force]
    simpa [hi,hh,marked_empty,hu,solos] using (norm_le_envelope w (permMatrix z)).trans ht
  have hh : 0 < h := sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)) hw)
  have hs : P.Control (permMatrix z) D w h 11 H.card ∨
      (Replaces (permMatrix z) D P.marks (11*w) ∧ ∀ l, 1 ≤ P.gain l) := by
    by_cases hl : h ≤ 1
    · left
      have ht : w * h^2 = a := by
        rw [show h^2 = _ from sq_sqrt (by positivity : 0 ≤ (a:ℝ)/w),mul_div_cancel₀ _ hw.ne']
      have hm' : (m:ℝ) ≤ 11*w := by unfold w; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hI : (P.marks.card : ℝ) ≤ w * h^2 := by
        rw [ht]; exact_mod_cast Nat.le_add_right I.card H.card
      have ho := off_bound hz (by norm_num : (0:ℝ) < 10) hc I v
      refine ⟨⟨hw,hh,hl,by norm_num,hm',hI,hf⟩,fun i j ↦ (hz (j,i)).le.trans
        (by norm_num),hb,?_,?_,?_,?_⟩
      · intro i j e r hr'
        rw [hn j (P.marked e)]
        exact ho j (P.marked e) r (fun t ↦ hr' (t.trans e.2.symm))
      · intro i j e l hl' hne
        rw [hn l hl']
        exact ho l hl' i (fun t ↦ hne ((mem_filter.mp e.1).2 l hl' (t.symm.trans e.2)))
      · intro i j e
        have hj : j ∈ I := P.marked e
        have hu : (a:ℝ) ≤ w*h := ht.ge.trans
          (mul_le_mul_of_nonneg_left (by nlinarith) hw.le)
        have hv : 0 ≤ Plan.variation (permMatrix z) (v j) / w^2 := by
          unfold Plan.variation; positivity
        have ht' : h + ‖residual z c j (v j)‖ ≤ P.gain j :=
          (le_add_of_nonneg_right hv).trans (gain_leaves _ _ _ _ _ _)
        have ha' : (a:ℝ) = I.card + (H.card:ℝ) := Nat.cast_add _ _
        change ‖∑ r, amplify w (markedMatrix z c I v) I r j‖ +
          (2*I.card + (H.card:ℝ)) ≤ 11*w*P.gain j
        simp only [amplify,Matrix.of_apply,ite_eq_left hj,← mul_sum,marked_sum z c v hj,
          norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw]
        linarith [mul_le_mul_of_nonneg_left ht' hw.le,mul_nonneg hw.le
          (norm_nonneg (residual z c j (v j))),Nat.cast_nonneg (α := ℝ) H.card,
          mul_nonneg hw.le (hh.le.trans (hf j))]
      intro i j e
      rw [show i = v j from e.2]
      have ht' : Plan.variation (permMatrix z) (v j) / w^2 ≤ P.gain j :=
        (le_add_of_nonneg_left (by positivity)).trans (gain_leaves _ _ _ _ _ _)
      linarith [(div_le_iff₀ (by positivity)).mp ht',mul_nonneg (sq_nonneg w)
        (hh.le.trans (hf j))]
    exact Or.inr ⟨hb,fun l ↦ (le_of_not_ge hl).trans (hf l)⟩
  have hu := forced_bound hp he hE hw (by norm_num : (1:ℝ) ≤ 11)
    (fun l ↦ hh.trans_le (hf l)) hs
  have ht : force H u (amplify w B I) = amplify w (force H u B) I := by
    ext
    simp only [force,amplify,Matrix.of_apply,mul_left_comm]
  change ‖(force H u (amplify w B I)).permanent‖ ≤ E * (requestsPlan I v g).cost _ at hu
  rw [ht,amplify_perm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hw,requests_cost] at hu
  apply le_of_mul_le_mul_left _ (pow_pos hw I.card)
  apply hu.trans_eq
  change E * (Plan.constant 11 ^ I.card * ∏ j ∈ solos I v, g j) =
    w ^ I.card * (E * (10 * Plan.constant 11 / m)^I.card * ∏ j ∈ solos I v, g j)
  rw [show 10 * Plan.constant 11 / m = Plan.constant 11 / w by unfold w; ring,
    div_pow (Plan.constant 11) w]
  field_simp

end
end
end Sudoku.Pinning
