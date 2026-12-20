module

public import Sudoku.SmallPermanent

/-! # Summing rectangle damping by rotating about a cheapest pivot -/

namespace Sudoku.Network.Masking
@[expose] public section
open Real Finset Mesh
open scoped Classical
noncomputable section
variable {m q : ℕ} {ζ : ℂ}

theorem pivot (hm : 0 < m) (z : Cell m → ℂ) :
    ∃ i j, (m : ℝ)^2 * load (permMatrix z) i j ≤ rectEnergy (permMatrix z) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨e,_,he⟩ := exists_min_image (univ : Finset (Cell m))
    (fun e ↦ load (permMatrix z) e.1 e.2) univ_nonempty
  refine ⟨e.1,e.2,?_⟩
  apply le_trans _ (sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦
    he (i,j) (mem_univ _))
  simp [sq,mul_assoc]

theorem root_neg [NeZero q] (hz : IsPrimitiveRoot ζ q) (u : Fin q) :
    ζ ^ (-u).val = (ζ ^ u.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← root_add hz]
  simp

def spread (z : Cell m → ℂ) := ∏ e, kernel (m / 128) (z e)

theorem pivot_rotation [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 0 < m)
    (k : Frequencies m q) :
    ∃ a b : Shifts m q, damping (phase ζ k) ≤ spread (rotate ζ (phase ζ k) a b) := by
  let z := phase ζ k
  obtain ⟨i,j,hij⟩ := pivot hm z
  let a : Shifts m q := fun l ↦ -k (l,i)
  let b : Shifts m q := fun r ↦ k (j,i) + -k (j,r)
  let w := rotate ζ z a b
  have hu (e) : ‖z e‖ = 1 := by simp [z,phase,hz.norm'_eq_one (NeZero.ne q)]
  have hw := Mesh.unit hz hu a b
  have he (l r) : defect (permMatrix z) i r j l = 2 * (1 - (w (l,r)).re) := by
    rw [← Scaling.phase_sq (hw _)]
    have hn (e) : z e ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
    have hx : w (l,r) - 1 =
        (z (j,i) * z (l,r) - z (l,i) * z (j,r)) / (z (l,i) * z (j,r)) := by
      change z (l,r) * ζ ^ (-k (l,i)).val * ζ ^ (k (j,i) + -k (j,r)).val - 1 = _
      rw [root_neg hz,root_add hz,root_neg hz]
      change z (l,r) * (z (l,i))⁻¹ * (z (j,i) * (z (j,r))⁻¹) - 1 = _
      field_simp [hn]
    rw [hx,norm_div,norm_mul,hu,hu,one_mul,div_one]
    rfl
  have ht : load (permMatrix z) i j = 2 * ∑ e, (1 - (w e).re) := by
    rw [load,sum_comm,Fintype.sum_prod_type]
    simp only [he,← mul_sum]
  refine ⟨a,b,?_⟩
  change damping z ≤ spread w
  simp only [damping,spread,kernel,← Real.exp_sum,← mul_sum,exp_le_exp]
  rw [div_le_iff₀ (by positivity)]
  rw [ht] at hij
  linarith

theorem pivot_sum [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 0 < m) :
    ∑ k : Frequencies m q, damping (phase ζ k) ≤
      ((q : ℝ)^m)^2 * scalar ζ q (m / 128) ^ (m^2) := by
  have he : ∑ k : Frequencies m q, spread (phase ζ k) =
      scalar ζ q (m / 128) ^ (m^2) := by
    rw [show (∑ k : Frequencies m q, spread (phase ζ k)) =
      ∏ _e : Cell m, ∑ j : Fin q, kernel (m / 128) (ζ ^ j.val) from
        (Fintype.prod_sum (fun _ : Cell m ↦ fun j : Fin q ↦ kernel (m / 128) (ζ ^ j.val))).symm]
    rw [prod_const,card_univ,show Fintype.card (Cell m) = m^2 by simp [Cell,sq]]
    rfl
  apply le_trans (b := ∑ k : Frequencies m q, ∑ a : Shifts m q, ∑ b : Shifts m q,
    spread (rotate ζ (phase ζ k) a b))
  · apply sum_le_sum
    intro k _
    obtain ⟨a,b,h⟩ := pivot_rotation hz hm k
    apply h.trans
    have hn (x y : Shifts m q) : 0 ≤ spread (rotate ζ (phase ζ k) x y) :=
      prod_nonneg fun _ _ ↦ (exp_pos _).le
    exact (single_le_sum (fun y _ ↦ hn a y) (mem_univ b)).trans
      (single_le_sum (fun x _ ↦ sum_nonneg fun y _ ↦ hn x y) (mem_univ a))
  rw [sum_comm]
  have hf (a : Shifts m q) :
      ∑ k : Frequencies m q, ∑ b : Shifts m q, spread (rotate ζ (phase ζ k) a b) =
        (q : ℝ)^m * scalar ζ q (m / 128) ^ (m^2) := by
    rw [sum_comm]
    simp only [rotate_sum hz,he,sum_const,card_univ,Shifts,Fintype.card_fun,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  simp only [hf,sum_const,card_univ,Shifts,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,sq,mul_assoc,le_refl]

theorem wide [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 100000 ≤ m) (hq : 4*m < q) :
    scalar ζ q (m / 128) ≤ q * (Mesh.mass m * exp 6) := by
  let n := m / 128
  have hn : 401 ≤ n := by unfold n; omega
  have hn' : 0 < n := by omega
  have hnm : n ≤ m := Nat.div_le_self _ _
  have hr : (n : ℝ) ≤ m / 128 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show n * 128 ≤ m by unfold n; omega)
  apply (scalar_mass hz hn' (by omega) hr).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : (m : ℝ) ≤ 16 ^ 2 * n := by
    exact_mod_cast (show m ≤ 16^2*n by unfold n; omega)
  have hc : 16 ≤ exp 5 := by
    have h := pow_le_pow_left₀ (by norm_num) (add_one_le_exp 1) 5
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  apply (mul_le_mul_of_nonneg_right (mass_ratio hn' hnm (by norm_num) ht) (exp_pos _).le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_pos (by omega)).le
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have : (401 : ℝ)/n ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact_mod_cast hn
  linarith

theorem damping_average (hm : 100000 ≤ m) (hz : IsPrimitiveRoot ζ (m^4)) :
    (∑ k : Frequencies m (m^4), damping (phase ζ k)) / ((m^4 : ℕ) : ℝ)^(m^2) ≤
      Mesh.mass m ^ (m^2) * exp (14 * (m : ℝ)^2) := by
  have hm' : 0 < m := by omega
  let _ : NeZero m := ⟨hm'.ne'⟩
  have hq : 4*m < m^4 := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right hm' (show 2 ≤ 4 by decide))
    nlinarith
  have ht : (((m^4 : ℕ) : ℝ)^m)^2 ≤ exp (8 * (m : ℝ)^2) := by
    rw [Nat.cast_pow]
    calc
      _ = exp (8 * m * log m) := by
        rw [show 8 * m * log m = 2 * (m * (4 * log m)) by ring,
          show (2 : ℝ) = ↑(2 : ℕ) by norm_num,show (4 : ℝ) = ↑(4 : ℕ) by norm_num,
          exp_nat_mul,exp_nat_mul,exp_nat_mul,exp_log (by positivity)]
      _ ≤ _ := by
        rw [exp_le_exp,sq,← mul_assoc]
        have hl := log_le_sub_one_of_pos (Nat.cast_pos.mpr hm' : (0 : ℝ) < m)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  apply (pivot_sum hz hm').trans
  apply (mul_le_mul ht (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ (exp_pos _).le)
    (wide hz hm hq) _) (pow_nonneg (sum_nonneg fun _ _ ↦ (exp_pos _).le) _)
      (exp_pos _).le).trans
  rw [mul_pow,mul_pow,← exp_nat_mul,Nat.cast_pow (α := ℝ) m 2,
    show 14 * (m : ℝ)^2 = 8 * (m : ℝ)^2 + (m : ℝ)^2 * 6 by ring,exp_add]
  exact le_of_eq (by ring)

end
end
end Sudoku.Network.Masking
