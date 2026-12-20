module

public import Sudoku.PinnedProduct

/-! # Deleting forced columns before paying for the marked ones -/

namespace Sudoku.Pinning
@[expose] public section
open Network Finset Real
open scoped Classical
noncomputable section
variable {n : ℕ} {K w h E : ℝ}

def MinorBound (w E : ℝ) (A : Square ℂ n) (H : Finset (Fin n)) :=
  ∀ (k : ℕ), k + H.card = n → ∀ (r c : Fin k ↪ Fin n), (∀ l, c l ∉ H) →
    envelope w (A.submatrix r c) ≤ E

theorem MinorBound.drop {A : Square ℂ (n+1)} {H : Finset (Fin (n+1))}
    (s : MinorBound w E A H) (i j : Fin (n+1)) (hj : j ∈ H) :
    MinorBound w E (minor A i j) (remaining H j) := by
  intro k hk r c hu
  exact s k (by rw [remaining_card hj]; omega) (r.trans ⟨skip i,skip_inj i⟩)
    (c.trans ⟨skip j,skip_inj j⟩) (fun l h ↦ hu l (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem plain_envelope {A B : Square ℂ n} {I : Finset (Fin n)}
    (hw : 0 < w) (hk : 0 ≤ K) (hb : Replaces A B I (K*w)) :
    ‖B.permanent‖ ≤ envelope w A * K^I.card := by
  induction n with
  | zero =>
    have hi : I = ∅ := Subsingleton.elim _ _
    simp [hi,envelope,Matrix.permanent_isEmpty]
  | succ n ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · have he : B = A := Matrix.ext fun i j ↦ hb.1 j (by simp) i
      simpa [he] using norm_le_envelope w A
    have ht (i) : ‖(minor B i j).permanent‖ ≤ envelope w A / w * K^(remaining I j).card :=
      (ih (hb.minor i j)).trans (mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hw).mpr (by rw [mul_comm]; exact envelope_minor w A i j)) (by positivity))
    rw [expand_column B j,remaining_card hj,pow_succ]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul]
    apply (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ht i) (norm_nonneg _)).trans
    rw [← sum_mul]
    have := envelope_nonneg w A
    apply (mul_le_mul_of_nonneg_right (hb.2 j hj) (by positivity :
      0 ≤ envelope w A / w * K^(remaining I j).card)).trans_eq
    field_simp

structure Pins (P : Plan n) (B D : Square ℂ n) (H : Finset (Fin n)) : Prop where
  free : ∀ j ∉ H, ∀ i, D i j = B i j
  disjoint : ∀ j ∈ H, j ∉ P.marks
  mass : ∀ j ∈ H, ∑ i, ‖D i j‖ ≤ 1
  hit : ∀ j ∈ H, ∀ i, D i j ≠ 0 → ∀ l, P.link i l → 1 ≤ P.gain l

theorem Pins.drop {P : Plan (n+1)} {H : Finset (Fin (n+1))} {B D : Square ℂ (n+1)}
    (s : Pins P B D H) (i j : Fin (n+1)) :
    Pins (P.drop i j) (minor B i j) (minor D i j) (remaining H j) where
  free _ hl r := s.free _ (fun e ↦ hl (mem_filter.mpr ⟨mem_univ _,e⟩)) (skip i r)
  disjoint l hl h := s.disjoint _ (mem_filter.mp hl).2 ((P.mem_drop i j l).mp h)
  mass l hl := (Plan.skip_sum_le i (fun r ↦ ‖D r (skip j l)‖) (fun _ ↦ norm_nonneg _)).trans
    (s.mass _ (mem_filter.mp hl).2)
  hit _ hl r hr k e := s.hit _ (mem_filter.mp hl).2 (skip i r) hr (skip j k) e

theorem Pins.cost {P : Plan (n+1)} {H : Finset (Fin (n+1))} {B D : Square ℂ (n+1)}
    (s : Pins P B D H) {i j : Fin (n+1)} (hj : j ∈ H) (hi : D i j ≠ 0)
    (hc : 0 < K) (hg : ∀ l, 0 < P.gain l) :
    (P.drop i j).cost K ≤ P.cost K := by
  have hu := s.disjoint j hj
  rw [P.drop_identity K i j,P.price_free K (fun _ e ↦ hu (P.marked e)),
    ite_eq_right hu,one_mul]
  apply le_mul_of_one_le_left ((P.drop i j).cost_pos hc fun l ↦ hg (skip j l)).le
  apply one_le_prod₀
  intro l _
  unfold Plan.weight
  split
  · exact s.hit j hj i hi _ ‹_›
  exact le_rfl

theorem forced_bound {P : Plan n} {H : Finset (Fin n)} {A B D : Square ℂ n}
    (hp : Pins P B D H) (he : MinorBound w E A H) (he₀ : 0 ≤ E)
    (hw : 0 < w) (hk : 1 ≤ K) (hg : ∀ l, 0 < P.gain l)
    (hs : P.Control A B w h K H.card ∨
      (Replaces A B P.marks (K*w) ∧ ∀ l, 1 ≤ P.gain l)) :
    ‖D.permanent‖ ≤ E * P.cost (Plan.constant K) := by
  have hc : 0 < Plan.constant K := by unfold Plan.constant; nlinarith
  induction n with
    | zero =>
      have hu : H = ∅ := Subsingleton.elim _ _
      have hi : P.marks = ∅ := Subsingleton.elim _ _
      have ht := he 0 (by simp [hu]) (Function.Embedding.refl _) (Function.Embedding.refl _)
        (by simp [hu])
      simpa [Plan.cost,Matrix.permanent_isEmpty,envelope] using ht
    | succ n ih =>
      rcases H.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
      · have hd : D = B := Matrix.ext fun i j ↦ hp.free j (by simp) i
        have ht : envelope w A ≤ E :=
          he _ (by simp) (Function.Embedding.refl _) (Function.Embedding.refl _) (by simp)
        rw [hd]
        apply le_trans _ (mul_le_mul_of_nonneg_right ht (P.cost_pos hc hg).le)
        rcases hs with s | ⟨s,hg'⟩
        · simp only [card_empty,Nat.cast_zero] at s
          exact s.permanent
        apply (plain_envelope hw (by linarith : 0 ≤ K) s).trans
        apply mul_le_mul_of_nonneg_left _ (envelope_nonneg _ _)
        have hle : K ≤ Plan.constant K := by unfold Plan.constant; nlinarith
        rw [← prod_const,← univ_inter P.marks,← prod_ite_mem]
        apply prod_le_prod₀
        · intro l _
          split <;> linarith
        intro l _
        rw [Plan.price]
        apply le_trans _ (le_mul_of_one_le_right _ _)
        · split <;> linarith
        · split <;> positivity
        apply one_le_prod₀
        intro i _
        unfold Plan.weight
        split <;> first | exact hg' _ | exact le_rfl
      have hn : 0 ≤ E * P.cost (Plan.constant K) := mul_nonneg he₀ (P.cost_pos hc hg).le
      rw [expand_column D j]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (show (∑ i, ‖D i j‖) * (E * P.cost (Plan.constant K)) ≤ _ from
        mul_le_of_le_one_left hn (hp.mass j hj))
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [norm_mul]
      by_cases hi : D i j = 0
      · simp [hi]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply le_trans _ (mul_le_mul_of_nonneg_left (hp.cost hj hi hc hg) he₀)
      rw [remaining_card hj] at hs
      apply ih (hp.drop i j) (he.drop i j hj) (fun l ↦ hg (skip j l))
      rcases hs with s | ⟨s,hg'⟩
      · left
        apply s.drop
        push_cast
        linarith [Nat.cast_le (α := ℝ) |>.mpr (P.drop_card i j)]
      exact Or.inr ⟨s.minor i j,fun l ↦ hg' (skip j l)⟩

end
end
end Sudoku.Pinning
