module

public import Sudoku.MeshGauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From continuous gauges to a finite cover of the intermediate region -/

namespace Sudoku.Mesh
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ} {z : Cell m → ℂ} {δ : ℝ}

def Close (z : Cell m → ℂ) (δ : ℝ) :=
  ∃ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) ∧ (∀ j, ‖b j‖ = 1) ∧
    LineBound (rescale z a b - 1) δ

def good (m : ℕ) : Set (Cell m → ℂ) :=
  {z | LineBound (z - 1) (1 / 10000000000) ∧ BalancedPhase z 1}

private theorem rounded [NeZero q] (hz : IsPrimitiveRoot ζ q)
    (hu : ∀ e, ‖z e‖ = 1) (hc : Close z δ) :
    ∃ a b : Shifts m q, LineBound (rotate ζ z a b - 1) (δ + 16 / q) := by
  obtain ⟨x,y,hx,hy,h⟩ := hc
  choose a ha using fun i ↦ mesh_near hz (hx i)
  choose b hb using fun j ↦ mesh_near hz (hy j)
  have he (e : Cell m) : ‖(rotate ζ z a b - 1) e‖ ≤
      ‖(rescale z x y - 1) e‖ + 16 / q := by
    have hv : rotate ζ z a b e - rescale z x y e =
        z e * ((ζ ^ (a e.1).val - x e.1) * ζ ^ (b e.2).val +
          x e.1 * (ζ ^ (b e.2).val - y e.2)) := by
      unfold rotate rescale linePhase; ring
    simp only [Pi.sub_apply, Pi.one_apply]
    rw [show rotate ζ z a b e - 1 =
      rescale z x y e - 1 + (rotate ζ z a b e - rescale z x y e) by ring, hv]
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    rw [norm_mul, hu, one_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow, hz.norm'_eq_one (NeZero.ne q), one_pow, mul_one,
      hx, one_mul]
    exact (add_le_add (ha e.1) (hb e.2)).trans_eq (by ring)
  have hl (l : Line m) : ∑ j, ‖(rotate ζ z a b - 1) (line l j)‖ ≤
      m * (δ + 16 / q) := by
    apply (sum_le_sum fun j _ ↦ he (line l j)).trans
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    exact add_le_add (h.line_le l) le_rfl
  exact ⟨a, b, fun i ↦ hl (.inl i), fun j ↦ hl (.inr j)⟩

theorem cover [NeZero q] (hz : IsPrimitiveRoot ζ q) (hq : 16 * m ^ 2 ≤ q)
    (hd : 6 * (δ + 16 / q) ≤ (1 / 10000000000 : ℝ) ^ 2)
    (hu : ∀ e, ‖z e‖ = 1) (hc : Close z δ) :
    ∃ a b : Shifts m q, rotate ζ z a b ∈ good m := by
  obtain ⟨a,b,h⟩ := rounded hz hu hc
  obtain ⟨c,d,hc',hd'⟩ := balance hz hq (unit hz hu a b) h hd
  have he : rotate ζ z (a+c) (b+d) = rotate ζ (rotate ζ z a b) c d := by
    simp only [rotate, rescale_rescale]
    have hv (x y : Shifts m q) : linePhase ζ (x + y) = linePhase ζ x * linePhase ζ y :=
      funext fun i ↦ root_add hz (x i) (y i)
    rw [hv, hv]
  exact ⟨a+c, b+d, he.symm ▸ (show rotate ζ (rotate ζ z a b) c d ∈ good m from ⟨hc',hd'⟩)⟩

theorem invariant [NeZero q] (hz : IsPrimitiveRoot ζ q) (a b : Shifts m q) :
    ‖integrand (rotate ζ z a b)‖ = ‖integrand z‖ := by
  have h (v : Shifts m q) (i) : ‖linePhase ζ v i‖ = 1 := by
    simp [linePhase, hz.norm'_eq_one (NeZero.ne q)]
  simp only [integrand, rotate, permanent_rescale, norm_div, norm_pow, norm_mul, norm_prod,
    rescale, h, mul_one, prod_const_one]

theorem rotate_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (a b : Shifts m q)
    (f : (Cell m → ℂ) → ℝ) :
    (∑ k : Cell m → Fin q, f (rotate ζ (phase ζ k) a b)) =
      ∑ k : Cell m → Fin q, f (phase ζ k) := by
  simp only [rotate, ← phase_shift hz]
  exact Equiv.sum_comp (Equiv.addRight (fun e : Cell m ↦ a e.1 + b e.2))
    (fun k ↦ f (phase ζ k))

/-- `R` is the removed comparison region. `P` can require many outliers
in the actual gauge, rather than in every gauge. -/
theorem cover_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hq : 16 * m ^ 2 ≤ q)
    (hd : 6 * (δ + 16 / q) ≤ (1 / 10000000000 : ℝ) ^ 2)
    (R P : Set (Cell m → ℂ))
    (hp : ∀ k : Cell m → Fin q, phase ζ k ∉ R →
      ∀ a b : Shifts m q, rotate ζ (phase ζ k) a b ∈ P) :
    (∑ k : Cell m → Fin q, (Rᶜ ∩ {w | Close w δ}).indicator
      (fun w ↦ ‖integrand w‖) (phase ζ k)) ≤
      ((q : ℝ) ^ m) ^ 2 * ∑ k : Cell m → Fin q, (good m ∩ P).indicator
        (fun w ↦ ‖integrand w‖) (phase ζ k) := by
  let f := (good m ∩ P).indicator (fun w ↦ ‖integrand w‖)
  have hf (w) : 0 ≤ f w := by
    simp only [f, Set.indicator]
    split
    · exact norm_nonneg _
    · exact le_rfl
  trans ∑ k : Cell m → Fin q, ∑ a : Shifts m q, ∑ b : Shifts m q,
    f (rotate ζ (phase ζ k) a b)
  · apply sum_le_sum
    intro k _
    by_cases h : phase ζ k ∈ Rᶜ ∩ {w | Close w δ}
    · rw [Set.indicator_of_mem h]
      have hu (e) : ‖phase ζ k e‖ = 1 := by simp [phase, hz.norm'_eq_one (NeZero.ne q)]
      obtain ⟨a,b,hg⟩ := cover hz hq hd hu h.2
      apply le_trans _ (single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦ hf _) (mem_univ a))
      apply le_trans _ (single_le_sum (fun _ _ ↦ hf _) (mem_univ b))
      rw [show f (rotate ζ (phase ζ k) a b) = ‖integrand (rotate ζ (phase ζ k) a b)‖ from
        Set.indicator_of_mem (show rotate ζ (phase ζ k) a b ∈ good m ∩ P from
          ⟨hg,hp k h.1 a b⟩) _, invariant hz]
    · rw [Set.indicator_of_notMem h]
      exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hf _
  · rw [sum_comm]
    have he (a : Shifts m q) :
        (∑ k : Cell m → Fin q, ∑ b : Shifts m q, f (rotate ζ (phase ζ k) a b)) =
          ∑ _b : Shifts m q, ∑ k : Cell m → Fin q, f (phase ζ k) := by
      rw [sum_comm]
      exact sum_congr rfl fun b _ ↦ rotate_sum hz a b f
    simp_rw [he]
    simp only [sum_const, card_univ, Shifts, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sq, mul_assoc, f, le_refl]

end
end
end Sudoku.Mesh
