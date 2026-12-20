module

public import Sudoku.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tilted mesh sums with repeated cells

An arbitrary map `p` ties together phase variables, possibly with different
mesh shifts on each occurrence. Keep one tilted weight per nonempty fibre
and discard the others using the pointwise bound by one.
-/

namespace Sudoku.Mesh
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ} {ρ : ℝ}

theorem exponent_nonpos (hm : 20000000000 ≤ m) (hr : 0 ≤ ρ)
    {w : ℂ} (hw : ‖w‖ = 1) (B : Finset (Line m)) (e : Cell m) :
    exponent m ρ (hits B e) w ≤ 0 := by
  have hn : 0 ≤ hits B e ∧ hits B e ≤ 2 := by rcases hits_cases B e with h|h <;> constructor <;> linarith
  have hp : 0 ≤ 1-w.re := sub_nonneg.mpr ((Complex.re_le_norm w).trans_eq hw)
  have ht : (20000000000:ℝ) ≤ m := by exact_mod_cast hm
  have he : (if ρ ≤ ‖w-1‖ then tilt m ρ else 0) ≤ (m:ℝ)*(1-w.re)/64 := by
    split
    · rename_i h
      have hh := pow_le_pow_left₀ hr h 2
      rw [Scaling.phase_sq hw] at hh
      unfold tilt
      linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]
    · positivity
  unfold exponent
  linarith only [he,hn.1,mul_le_mul_of_nonneg_right ht hp,
    mul_le_mul_of_nonneg_left hn.2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp),hp]

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def rank (p : I → J) := (univ.image p).card

theorem compressed_product (p : I → J) (g : I → Fin q → ℝ) {c : ℝ}
    (hg : ∀ i j, 0 ≤ g i j) (hu : ∀ i j, g i j ≤ 1) (hc : ∀ i, ∑ j, g i j ≤ c) :
    (∑ w : J → Fin q, ∏ i, g i (w (p i))) ≤ c ^ rank p * (q:ℝ)^(Fintype.card J - rank p) := by
  let S := univ.image p
  let G (a : J) (j : Fin q) := ∏ i ∈ univ.filter (fun i ↦ p i = a), g i j
  have he (w : J → Fin q) : ∏ i, g i (w (p i)) = ∏ a, G a (w a) := by
    rw [← prod_fiberwise univ p (fun i ↦ g i (w (p i)))]
    exact prod_congr rfl fun a _ ↦ prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
  have hb (a : J) (ha : a ∈ S) : ∑ j, G a j ≤ c := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    apply le_trans _ (hc i)
    apply sum_le_sum
    intro j _
    unfold G
    rw [← mul_prod_erase _ _ (show i ∈ univ.filter (fun x ↦ p x = p i) from
      mem_filter.mpr ⟨hi,rfl⟩)]
    exact mul_le_of_le_one_right (hg _ _) (prod_le_one₀ (fun _ _ ↦ hg _ _) (fun _ _ ↦ hu _ _))
  have ho (a : J) (ha : a ∈ Sᶜ) : ∑ j, G a j = q := by
    have ht : ∀ i, p i ≠ a := fun i h ↦ (mem_compl.mp ha) (mem_image.mpr ⟨i,mem_univ _,h⟩)
    simp [G,ht]
  simp_rw [he]
  rw [← Fintype.prod_sum G,← prod_mul_prod_compl S,prod_congr rfl ho,prod_const,card_compl]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ hg _ _)
    hb).trans_eq (prod_const _)

theorem compressed_weight [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hr : 0 ≤ ρ) (B : Finset (Line m)) (p : Cell m → J) (v : Cell m → Fin q) :
    (∑ w : J → Fin q, weight B ρ (phase ζ (w ∘ p + v))) ≤
      cost ζ q m ρ ^ rank p * (q:ℝ)^(Fintype.card J - rank p) := by
  let g (e : Cell m) (j : Fin q) := exp (exponent m ρ (hits B e) (ζ ^ j.val))
  apply compressed_product p (fun e j ↦ g e (j + v e)) (fun _ _ ↦ (exp_pos _).le)
  · intro e j
    apply exp_le_one_iff.mpr
    exact exponent_nonpos hm hr (by simp [hz.norm'_eq_one (NeZero.ne q)]) B e
  · intro e
    exact (Equiv.sum_comp (Equiv.addRight (v e)) (g e)).trans_le (cell_sum hz hm hr B e)

variable {K : ℕ} {δ : ℝ}

def Many (ρ : ℝ) (K : ℕ) (z : Cell m → ℂ) : Prop :=
  ∀ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) → (∀ j, ‖b j‖ = 1) →
    rescale z a b ∈ outliers ρ K

theorem compressed_cover [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hr : 0 ≤ ρ) (hq : 16*m^2 ≤ q) (hd : 6*(δ + 16/q) ≤ (1/10000000000 : ℝ)^2)
    (p : Cell m → J) (K : ℕ) :
    (∑ w : J → Fin q, {z | Close z δ ∧ Many ρ K z}.indicator
      (fun z ↦ ‖integrand z‖) (phase ζ (w ∘ p))) ≤
      ((q:ℝ)^m)^2 * (exp (400000000000*m - K*tilt m ρ) *
        (4^m * (cost ζ q m ρ ^ rank p * (q:ℝ)^(Fintype.card J - rank p)))) := by
  let c := exp (400000000000*m - K*tilt m ρ)
  let U (a b : Shifts m q) (w : J → Fin q) :=
    c * ∑ B : Finset (Line m), weight B ρ (rotate ζ (phase ζ (w ∘ p)) a b)
  have hn (a b w) : 0 ≤ U a b w := mul_nonneg (exp_pos _).le
    (sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ (exp_pos _).le)
  have hv (a : Shifts m q) (i) : ‖linePhase ζ a i‖ = 1 := by
    simp [linePhase,hz.norm'_eq_one (NeZero.ne q)]
  apply le_trans (b := ∑ w : J → Fin q, ∑ a : Shifts m q, ∑ b : Shifts m q, U a b w)
  · apply sum_le_sum
    intro w _
    by_cases he : Close (phase ζ (w ∘ p)) δ ∧ Many ρ K (phase ζ (w ∘ p))
    · have hu (e) : ‖phase ζ (w ∘ p) e‖ = 1 := by simp [phase,hz.norm'_eq_one (NeZero.ne q)]
      obtain ⟨a,b,hb⟩ := cover hz hq hd hu he.1
      rw [Set.indicator_of_mem (show phase ζ (w ∘ p) ∈ {z | Close z δ ∧ Many ρ K z} from he),
        ← invariant hz a b]
      apply le_trans (b := U a b w)
      · apply (tilted (by omega) (unit hz hu a b) hb (he.2 _ _ (hv a) (hv b))).trans
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        exact single_le_sum (f := fun B ↦ weight B ρ (rotate ζ (phase ζ (w ∘ p)) a b))
          (fun _ _ ↦ prod_nonneg fun _ _ ↦ (exp_pos _).le) (mem_univ _)
      · exact (single_le_sum (fun b _ ↦ hn a b w) (mem_univ b)).trans
          (single_le_sum (fun a _ ↦ sum_nonneg fun b _ ↦ hn a b w) (mem_univ a))
    · rw [Set.indicator_of_notMem (show phase ζ (w ∘ p) ∉ {z | Close z δ ∧ Many ρ K z} from he)]
      exact sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ hn a b w
  have ht (a b : Shifts m q) : ∑ w, U a b w ≤ c *
      (4^m * (cost ζ q m ρ ^ rank p * (q:ℝ)^(Fintype.card J - rank p))) := by
    unfold U
    rw [← mul_sum,sum_comm]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    simp only [rotate,← phase_shift hz]
    apply (sum_le_sum fun B _ ↦ compressed_weight hz hm hr B p
      (fun e ↦ a e.1 + b e.2)).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,Nat.cast_pow]
    simp only [Line,Fintype.card_sum,Fintype.card_fin,Nat.cast_ofNat,pow_add,← mul_pow]
    norm_num
  rw [sum_comm]
  apply (sum_le_sum (fun a _ ↦ (sum_comm.trans_le (sum_le_sum fun b _ ↦ ht a b)))).trans_eq
  simp [Shifts,sq,mul_assoc,c]

end
end
end Sudoku.Mesh
