module

public import Sudoku.RectangleDamping
public import Sudoku.PivotMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the rectangular damping by pivot rotation -/

namespace Sudoku.Rect
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
variable {m k q : ℕ} {ζ : ℂ}

theorem weight_sum (hk : k < m) : (∑ e : Index m k, (copies m e.1 : ℝ)) = (m:ℝ)^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp [copies,Nat.cast_sub hk.le]
  ring

theorem pivot (hm : 0 < m) (hk : k < m) (z : Array m k) :
    ∃ e, (m:ℝ)^2 * (∑ d, cross z e d) ≤ energy z := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨e,_,he⟩ := exists_min_image (univ : Finset (Index m k))
    (fun e ↦ ∑ d, cross z e d) univ_nonempty
  refine ⟨e,?_⟩
  rw [← weight_sum hk,sum_mul,energy]
  apply sum_le_sum
  intro i hi
  apply (mul_le_mul_of_nonneg_left (he i hi) (Nat.cast_nonneg _)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have ht : (1:ℝ) ≤ copies m j.1 := by
    exact_mod_cast (show 1 ≤ copies m j.1 by cases j.1 <;> simp [copies]; omega)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) ht) (sq_nonneg _)

def spread (z : Array m k) := ∏ e, Mesh.kernel (m/1024) (z e)
def envelope (z : Array m k) := exp (-(energy z / (2048 * (m:ℝ))))

def offset [NeZero q] (a : Line m k → Fin q) : Index m k → Fin q :=
  fun d ↦ a (.inl d.1) + a (.inr d.2)

theorem rotation [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 0 < m) (hk : k < m)
    (w : Index m k → Fin q) :
    ∃ a : Line m k → Fin q, envelope (phase ζ w) ≤ spread (phase ζ (w + offset a)) := by
  let z := phase ζ w
  obtain ⟨e,he⟩ := pivot hm hk z
  let a : Line m k → Fin q := Sum.elim (fun r ↦ -w (r,e.2)) (fun c ↦ w e + -w (e.1,c))
  let v := phase ζ (w + offset a)
  have hu (i) : ‖z i‖ = 1 := by simp [z,phase,hz.norm'_eq_one (NeZero.ne q)]
  have hv (i) : ‖v i‖ = 1 := by simp [v,phase,hz.norm'_eq_one (NeZero.ne q)]
  have hc (d) : cross z e d = 2 * (1 - (v d).re) := by
    rw [← Scaling.phase_sq (hv d)]
    have hn (i) : z i ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
    have hx : v d - 1 = (z e * z d - z (d.1,e.2) * z (e.1,d.2)) /
        (z (d.1,e.2) * z (e.1,d.2)) := by
      change ζ ^ (w d + (-w (d.1,e.2) + (w e + -w (e.1,d.2)))).val - 1 = _
      rw [root_add hz,root_add hz,root_add hz,Network.Masking.root_neg hz,
        Network.Masking.root_neg hz]
      change z d * ((z (d.1,e.2))⁻¹ * (z e * (z (e.1,d.2))⁻¹)) - 1 = _
      field_simp [hn]
    rw [hx,norm_div,norm_mul,hu,hu,one_mul,div_one]
    rfl
  refine ⟨a,?_⟩
  change envelope z ≤ spread v
  simp only [hc,← mul_sum] at he
  simp only [envelope,spread,Mesh.kernel,← exp_sum,← mul_sum,exp_le_exp]
  rw [neg_mul,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  linarith

theorem spread_sum (ζ : ℂ) (q m k : ℕ) :
    ∑ w : Index m k → Fin q, spread (phase ζ w) =
      Mesh.scalar ζ q (m / 1024) ^ Fintype.card (Index m k) := by
  rw [show (∑ w : Index m k → Fin q, spread (phase ζ w)) =
      ∏ _ : Index m k, ∑ j : Fin q, Mesh.kernel (m / 1024) (ζ ^ j.val) from
        (Fintype.prod_sum (fun _ : Index m k ↦ fun j : Fin q ↦
          Mesh.kernel (m / 1024) (ζ ^ j.val))).symm]
  rw [prod_const,card_univ]; rfl

theorem envelope_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 0 < m) (hk : k < m) :
    ∑ w : Index m k → Fin q, envelope (phase ζ w) ≤
      (q:ℝ)^(k+1+m) * Mesh.scalar ζ q (m / 1024) ^ Fintype.card (Index m k) := by
  apply le_trans (b := ∑ w : Index m k → Fin q, ∑ a : Line m k → Fin q,
    spread (phase ζ (w + offset a)))
  · apply sum_le_sum
    intro w _
    obtain ⟨a,ha⟩ := rotation hz hm hk w
    exact ha.trans (single_le_sum (f := fun u ↦ spread (phase ζ (w + offset u)))
      (fun _ _ ↦ prod_nonneg fun _ _ ↦ (exp_pos _).le) (mem_univ a))
  rw [sum_comm]
  have he (a : Line m k → Fin q) :
      (∑ w, spread (phase ζ (w + offset a))) =
      Mesh.scalar ζ q (m / 1024) ^ Fintype.card (Index m k) :=
    (Equiv.sum_comp (Equiv.addRight (offset a)) (fun w ↦ spread (phase ζ w))).trans
      (spread_sum ζ q m k)
  simp [he,Line]

theorem scalar_bound [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 1000000 ≤ m) (hq : 4*m < q) :
    Mesh.scalar ζ q (m/1024) ≤ q * (Mesh.mass m * exp 8) := by
  let n := m / 1024
  have hn : 401 ≤ n := by unfold n; omega
  have hp : 0 < n := by omega
  have hl : n ≤ m := Nat.div_le_self _ _
  have hr : (n : ℝ) ≤ m / 1024 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show n * 1024 ≤ m by unfold n; omega)
  apply (Mesh.scalar_mass hz hp (by omega) hr).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : (m : ℝ) ≤ 64 ^ 2 * n := by
    exact_mod_cast (show m ≤ 64^2*n by unfold n; omega)
  have hc : 64 ≤ exp 7 := by
    have h := pow_le_pow_left₀ (by norm_num) (add_one_le_exp 1) 7
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  apply (mul_le_mul_of_nonneg_right (Mesh.mass_ratio hp hl (by norm_num) ht) (exp_pos _).le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Mesh.mass_pos (by omega)).le
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have : (401 : ℝ)/n ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact_mod_cast hn
  linarith

end
end
end Sudoku.Rect
