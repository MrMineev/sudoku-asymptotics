module

public import Sudoku.RectangleDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Marked observables normalized separately at each available square -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Mesh
open Real (sqrt_mul sqrt_sq)
open scoped Classical BigOperators
noncomputable section
variable {m k h : ℕ} {ζ : ℂ} {P : Finset (Marks m k)} {C B : ℝ}

theorem generating_same (f g : Placement m h) (z : Array m k) :
    generating f z = generating g z := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  rw [generating_product,generating_product,← Equiv.prod_comp π (fun s ↦ factor g s z)]
  apply prod_congr rfl
  intro s _
  have hp (c) : permits f s c ↔ permits g (π s) c := by
    unfold permits
    simp only [← hπ,EmbeddingLike.apply_eq_iff_eq]
  let e : Allowed f s ≃ Allowed g (π s) := (Equiv.refl _).subtypeEquiv (hp ·)
  let b := Equiv.embeddingCongr (.refl (Fin k)) e
  rw [factor,factor,← Fintype.card_congr b,← Equiv.sum_comp b]
  congr 1
  apply sum_congr rfl
  intro a _
  have ha (i) : (b a i).val = (a i).val := rfl
  congr 1
  funext j
  rcases j with ⟨_|i,c⟩ <;> simp [entry,ha,hp]

def localRatio (g : Placement m h) (z : Array m k) (L : Inserts m k) :=
  ∏ s, factor g s (modify z (L s)) / factor g s z

theorem ratio_permanent {g : Placement m h} (a : Draw g k) (z : Array m k)
    (L : Inserts m k) :
    localRatio g z L = ∏ s, (expanded (a s) (modify z (L s))).permanent /
      (expanded (a s) z).permanent := by
  apply prod_congr rfl
  intro s _
  rw [factor_eq (a s),factor_eq (a s),div_div_div_cancel_right₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

def observable (f : Placement m h) (b : Fin k → Bool) (u : Labels m k)
    (z : Array m k) (c : Centre m k) : Tests m k := fun p x ↦
  (Fintype.card (BoxOrder m h) : ℂ)⁻¹ * (Fintype.card (X m):ℂ) ^ (pinned b).card *
    ∑ y, (∑ π, localRatio (permuted f π) z (insertions b u c p y)) * response p x y

theorem normalized_eq (hk : k < m) (f : Placement m h) (b : Fin k → Bool) (u : Labels m k)
    (z : Array m k) (c : Array m k → Centre m k) (hn : generating f z ≠ 0) :
    normalized f (pinWeight b u) c z = ratio f z • observable f b u z (c z) := by
  have ht (g : Placement m h) (L : Inserts m k) :
      (∑ a : Draw g k, monomial z (Rect.profile a) * evaluate L (raw a)) =
        (multiplicity m k h : ℂ) * (generating f z * localRatio g z L) := by
    rw [marked_product,draw_card,localRatio,prod_div_distrib,← generating_product,
      generating_same g f,mul_div_cancel₀ _ hn]
  obtain ⟨a,_⟩ := generating_permanents hk f z
  have hx : (multiplicity m k h : ℂ) ≠ 0 := by
    have : Nonempty (Draw f k) := ⟨a⟩
    rw [← draw_card f]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  funext p x
  have he (g : Placement m h) :
      (∑ a : Draw g k, monomial z (Rect.profile a) * (pinWeight b u (raw a) : ℂ) *
        observe (c z) (raw a) p x) =
      (multiplicity m k h : ℂ) * generating f z * (Fintype.card (X m):ℂ) ^ (pinned b).card *
        ∑ y, localRatio g z (insertions b u (c z) p y) * response p x y := by
    simp only [observe_eq,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    have haux (a : Draw g k) :
        monomial z (Rect.profile a) * (pinWeight b u (raw a) : ℂ) *
            (readTests (c z) p (raw a) y * response p x y) =
          monomial z (Rect.profile a) * evaluate (insertions b u (c z) p y) (raw a) *
            ((Fintype.card (X m):ℂ) ^ (pinned b).card * response p x y) := by
      rw [mul_assoc,← mul_assoc (↑(pinWeight b u (raw a)) : ℂ),insertion_test]
      ring
    simp_rw [haux]
    rw [← sum_mul,ht]
    ring
  simp only [normalized,polynomial,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,he,
    ← mul_sum,observable,ratio]
  rw [sum_comm (s := (univ : Finset (BoxOrder m h)))]
  simp_rw [← sum_mul]
  field_simp

theorem size_smul (P : Finset (Marks m k)) (a : ℂ) (F : Tests m k) :
    size P (a • F) = ‖a‖ * size P F := by
  simp only [size_product,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← mul_sum,
    sqrt_mul (sq_nonneg ‖a‖),sqrt_sq (norm_nonneg _)]
  ring

theorem disc_small (hg : 10^16 ≤ growth m) :
    64*radius m + 6*cutoff m/(m:ℝ) ≤ 1/4096 := by
  have ht : radius m ≤ 1/growth m := one_div_le_one_div_of_le (by linarith)
    (le_self_pow₀ (by linarith) (by decide : 9 ≠ 0))
  have hr := ht.trans (one_div_le_one_div_of_le (by norm_num) hg)
  have he : 6*(cutoff m:ℝ)/m = 2*(3*cutoff m/(m:ℝ)) := by ring
  linarith [cutoff_small hg]

theorem observable_bound (hm : 2 ≤ m) (hg : 10^16 ≤ growth m)
    (hh : h < m) (hk : k+1 < m) (hz : IsPrimitiveRoot ζ (m^6)) (hu : Dominates m k h ζ)
    (hp : ClosedDegrees P) (f : Placement m h) (b : Fin k → Bool) (u : Labels m k)
    (c : Array m k → Centre m k) (hc : 0 ≤ C)
    (hd : ∀ z, Disc (64*radius m) (cutoff m) z → size P (observable f b u z (c z)) ≤ C)
    (hb : 0 ≤ B) {a : Array m k → Centre m k}
    (ho : size P (outerPart ζ (m^6) f (pinWeight b u) a) ≤ prob m k h * B) :
    ∑ p ∈ P, rms (measured f (pinWeight b u) p)^2 ≤ (26*C+B)^2 := by
  apply contraction hm hg hh hk hz hu hp f _ c hc _ hb ho
  intro z hd'
  have hn := (hd'.nonzero hm hh (by omega) (by unfold radius growth; positivity)
    (disc_small hg) f).1
  rw [normalized_eq (by omega) f b u z c hn,size_smul]
  exact mul_le_mul_of_nonneg_left (hd z hd') (norm_nonneg _)

end
end
end Sudoku.Rect.Stack
