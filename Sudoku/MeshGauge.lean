module

public import Sudoku.MeshRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Balancing all lines by a finite gauge

Minimize total real deficit over mesh shifts. Each row can copy the
shift of a cheapest row. Thus if the input has small absolute line
means then every row of the minimizer has small deficit, and likewise
for columns by transposition.
-/

namespace Sudoku.Mesh
@[expose] public section
open Finset Scaling
noncomputable section
variable {m q : ℕ} {ζ : ℂ} {z : Cell m → ℂ} {δ : ℝ}

def rotate (ζ : ℂ) (z : Cell m → ℂ) (a b : Shifts m q) :=
  rescale z (linePhase ζ a) (linePhase ζ b)

def flip (z : Cell m → ℂ) (e : Cell m) := z e.swap

theorem flip_rotate (ζ : ℂ) (z : Cell m → ℂ) (a b : Shifts m q) :
    flip (rotate ζ z a b) = rotate ζ (flip z) b a := by
  funext e
  exact mul_right_comm _ _ _

theorem flip_deficit (z : Cell m → ℂ) : deficit (flip z) = deficit z := by
  rw [deficit, sum_comm]; rfl

theorem unit [NeZero q] (hz : IsPrimitiveRoot ζ q) (hu : ∀ e, ‖z e‖ = 1)
    (a b : Shifts m q) (e) : ‖rotate ζ z a b e‖ = 1 := by
  simp [rotate, rescale, linePhase, hu, hz.norm'_eq_one (NeZero.ne q)]

def Best (ζ : ℂ) (z : Cell m → ℂ) (a b : Shifts m q) : Prop :=
  ∀ c d : Shifts m q, deficit (rotate ζ z a b) ≤ deficit (rotate ζ z c d)

variable {a b : Shifts m q}

theorem Best.flip_best (h : Best ζ z a b) : Best ζ (flip z) b a := by
  intro c d
  rw [← flip_rotate, ← flip_rotate, flip_deficit, flip_deficit]
  exact h d c

private theorem Best.row (h : Best ζ z a b) (i : Fin m) (k : Fin q) :
    lineCost (rotate ζ z a b) (.inl i) ≤
      ∑ j, (1 - (z (i,j) * ζ ^ k.val * linePhase ζ b j).re) := by
  let c := Function.update a i k
  have ht := h c b
  let f (v : Shifts m q) (r : Fin m) := lineCost (rotate ζ z v b) (.inl r)
  have he : ∑ r ∈ univ.erase i, f a r = ∑ r ∈ univ.erase i, f c r := by
    apply sum_congr rfl
    intro r hr
    simp only [f, c, lineCost, line, rotate, rescale, linePhase,
      Function.update_of_ne (ne_of_mem_erase hr)]
  change ∑ r, f a r ≤ ∑ r, f c r at ht
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (f c) (mem_univ i), he,
    add_le_add_iff_right] at ht
  simpa [f, c, lineCost, line, rotate, rescale, linePhase] using ht

private theorem Best.imag [NeZero q] (h : Best ζ z a b) (hz : IsPrimitiveRoot ζ q)
    (hq : 16 * m ^ 2 ≤ q) (hu : ∀ e, ‖z e‖ = 1) (i : Fin m) :
    |∑ j, (rotate ζ z a b (i,j)).im| ≤ 1 := by
  rw [← Complex.im_sum]
  apply mesh_im hz hq
  · apply (norm_sum_le _ _).trans
    simp [unit hz hu]
  intro k
  obtain ⟨r, hr, he⟩ := hz.eq_pow_of_pow_eq_one
    (show (linePhase ζ a i * ζ ^ k.val) ^ q = 1 by
      rw [linePhase, ← pow_add, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow])
  have ht := h.row i ⟨r,hr⟩
  rw [lineCost, sum_sub_distrib, sum_sub_distrib, sub_le_sub_iff_left] at ht
  rw [sum_mul, Complex.re_sum, Complex.re_sum]
  apply le_trans _ ht
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  change (z (i,j) * linePhase ζ a i * linePhase ζ b j * ζ ^ k.val).re =
    (z (i,j) * ζ ^ r * linePhase ζ b j).re
  rw [he, mul_right_comm, mul_assoc (z (i,j))]

private theorem copy {v w u : ℂ} (hu : ‖u‖ = 1) :
    1 - (v * u).re ≤ (1 - (w * u).re) + ‖v - 1‖ + ‖w - 1‖ := by
  have ht := Complex.re_le_norm ((w - v) * u)
  rw [norm_mul, hu, mul_one, sub_mul, Complex.sub_re] at ht
  linarith [norm_sub_le (w - 1) (v - 1), show ‖w - 1 - (v - 1)‖ = ‖w - v‖ by
    rw [sub_sub_sub_cancel_right]]

private theorem Best.cost [NeZero q] (h : Best ζ z a b) (hz : IsPrimitiveRoot ζ q)
    (hl : LineBound (z - 1) δ) (i : Fin m) :
    lineCost (rotate ζ z a b) (.inl i) ≤ 3 * m * δ := by
  let f (r : Fin m) := lineCost (rotate ζ z a b) (.inl r)
  obtain ⟨r, _, hr⟩ := exists_min_image univ f ⟨i, mem_univ _⟩
  have hmin : f r ≤ m * δ := by
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
    apply le_of_mul_le_mul_left _ hp
    have ht := sum_le_sum (s := univ) fun k hk ↦ hr k hk
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    apply ht.trans
    have h0 : rotate ζ z (0 : Shifts m q) 0 = z := by
      funext e; simp [rotate, rescale, linePhase]
    have hb := h 0 0
    rw [h0] at hb
    apply hb.trans
    exact (sum_le_sum (s := univ) fun k _ ↦ lineCost_le hl (.inl k)).trans_eq (by simp)
  apply (h.row i (a r)).trans
  have hc (j : Fin m) :
      1 - (z (i,j) * ζ ^ (a r).val * linePhase ζ b j).re ≤
      (1 - (rotate ζ z a b (r,j)).re) + ‖(z - 1) (i,j)‖ + ‖(z - 1) (r,j)‖ := by
    have hu : ‖ζ ^ (a r).val * linePhase ζ b j‖ = 1 := by
      simp [linePhase, hz.norm'_eq_one (NeZero.ne q)]
    simpa only [mul_assoc, rotate, rescale, linePhase, Pi.sub_apply, Pi.one_apply]
      using copy (v := z (i,j)) (w := z (r,j)) hu
  apply (sum_le_sum fun j _ ↦ hc j).trans
  rw [sum_add_distrib, sum_add_distrib]
  change f r + _ + _ ≤ _
  linarith only [hmin, hl.rows i, hl.rows r]

private theorem Best.absolute [NeZero q] (h : Best ζ z a b) (hz : IsPrimitiveRoot ζ q)
    (hu : ∀ e, ‖z e‖ = 1) (hl : LineBound (z - 1) δ)
    (hd : 6 * δ ≤ (1 / 10000000000 : ℝ) ^ 2) (i : Fin m) :
    (∑ j, ‖(rotate ζ z a b - 1) (i,j)‖) ≤ m * (1 / 10000000000 : ℝ) := by
  let w := rotate ζ z a b
  have ht : (∑ j, ‖w (i,j) - 1‖) ^ 2 ≤ (m : ℝ) * ∑ j, ‖w (i,j) - 1‖ ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m ↦ (1 : ℝ))
      (fun j ↦ ‖w (i,j) - 1‖)
  simp_rw [show ∀ j, ‖w (i,j) - 1‖ ^ 2 = 2 * (1 - (w (i,j)).re) from
    fun j ↦ phase_sq (unit hz hu a b (i,j)), ← mul_sum] at ht
  have hc : (∑ j, (1 - (w (i,j)).re)) ≤ 3 * m * δ := h.cost hz hl i
  apply le_of_sq_le_sq _ (by positivity)
  change (∑ j, ‖w (i,j) - 1‖) ^ 2 ≤ _
  linarith only [ht, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left hd (sq_nonneg (m : ℝ))]

theorem balance [NeZero q] (hz : IsPrimitiveRoot ζ q) (hq : 16 * m ^ 2 ≤ q)
    (hu : ∀ e, ‖z e‖ = 1) (hl : LineBound (z - 1) δ)
    (hd : 6 * δ ≤ (1 / 10000000000 : ℝ) ^ 2) :
    ∃ a b : Shifts m q, LineBound (rotate ζ z a b - 1) (1 / 10000000000) ∧
      BalancedPhase (rotate ζ z a b) 1 := by
  obtain ⟨⟨a,b⟩, _, hab⟩ := exists_min_image univ
    (fun p : Shifts m q × Shifts m q ↦ deficit (rotate ζ z p.1 p.2)) univ_nonempty
  have h : Best ζ z a b := fun c d ↦ hab (c,d) (mem_univ _)
  have hf : LineBound (flip z - 1) δ := ⟨hl.cols, hl.rows⟩
  have hf' : ∀ e, ‖flip z e‖ = 1 := fun e ↦ hu e.swap
  refine ⟨a,b, ⟨h.absolute hz hu hl hd, ?_⟩, ?_⟩
  · intro i
    have ht := h.flip_best.absolute hz hf' hf hd i
    rw [← flip_rotate] at ht
    exact ht
  · rintro (i | j)
    · exact h.imag hz hq hu i
    · have ht := h.flip_best.imag hz hq hf' j
      rw [← flip_rotate] at ht
      exact ht

end
end
end Sudoku.Mesh
