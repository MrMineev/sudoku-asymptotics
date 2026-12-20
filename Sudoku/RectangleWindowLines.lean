module

public import Sudoku.RectangleWindowGauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Detecting a spread pair on almost every one-slot minor -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Pinning
open scoped Classical
noncomputable section
variable {m k n : ℕ} {w : Array m k} {e : Fin k ↪ Fin m} {a b : Fin m → ℂ}

theorem shared_line (ha : ∀ i, ‖a i‖ = 1) {i l : Fin m} (h : slot e i = slot e l)
    (hl : least (row (rescale (unfoldRows e w) a b) l)) :
    loss (row (rescale (unfoldRows e w) a b) l) ≤
      loss (row (rescale (unfoldRows e w) a b) i) := by
  apply (hl (a i/a l) (by simp [ha])).trans_eq
  have : a l ≠ 0 := norm_ne_zero_iff.mp (by simp [ha])
  apply congrArg loss
  funext j
  simp only [row,rescale,unfoldRows,h]
  field_simp

theorem compress_lines (hk : k < m) (hw : ∀ x, ‖w x‖ = 1)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hl : ∀ i, least (row (rescale (unfoldRows (slotMap hk.le) w) a b) i))
    (hv : mass (rescale (unfoldRows (slotMap hk.le) w) a b) ≤ 30000 * m)
    (hr : ∀ i, loss (row (rescale (unfoldRows (slotMap hk.le) w) a b) i) ≤ (m:ℝ)/10^12)
    (hc : ∀ j, loss (row (Mesh.flip (rescale (unfoldRows (slotMap hk.le) w) a b)) j) ≤
      (m:ℝ)/10^12) : Smooth hk.le w := by
  let E := slotMap hk.le
  let Z := rescale (unfoldRows E w) a b
  have hm := Nat.zero_lt_of_lt hk
  choose r hr' using slot_onto hk E
  let u (i) := r (slot E i)
  let g : Line m k → ℂ := Sum.elim (a ∘ r) b
  have hg (i j) : gauge g w (slot E i,j) = Z (u i,j) := by
    simp [gauge_apply,g,Z,u,rescale,unfoldRows,hr']
  have he (i j) : ‖a (u i)-a i‖ = ‖Z (u i,j) - Z (i,j)‖ := by
    simp only [Z,rescale,unfoldRows,u,hr',← sub_mul,← mul_sub,norm_mul,hw,hb,one_mul,mul_one]
  have hx (i) : ‖a (u i)-a i‖ ≤ 2/10^6 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
    have ht := sum_le_sum (s := univ) fun j _ ↦ (he i j).le.trans
      (norm_sub_le_norm_sub_add_norm_sub _ 1 _)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,
      norm_sub_rev (1:ℂ)] at ht
    change _ ≤ (∑ j, ‖row Z (u i) j-1‖) + ∑ j, ‖row Z i j-1‖ at ht
    exact ht.trans ((add_le_add (loss_line (hr _)) (loss_line (hr _))).trans_eq (by ring))
  refine ⟨g,fun l ↦ norm_ne_zero_iff.mp ?_,fun x ↦ ?_,?_,?_,?_⟩
  · cases l <;> simp [g,ha,hb]
  · simp [gauge_apply,g,ha,hb,hw]
  · rw [deviation,div_le_iff₀ (by positivity)]
    have ht : mass (unfoldRows E (gauge g w)) ≤ mass Z := by
      apply sum_le_sum
      intro i _
      have h : row (unfoldRows E (gauge g w)) i = row Z (u i) := funext (hg i)
      rw [h]
      exact shared_line ha (hr' (slot E i)).symm (hl (u i))
    have hs (f : Fin k ↪ Fin m) :
        mass (unfoldRows f (gauge g w)) = ∑ x, squareCost (gauge g w) x := by
      simpa only [mass,loss,row,unfoldRows,squareCost,Fintype.sum_prod_type,atCell] using
        sum_unfold f (fun x ↦ ‖gauge g w x-1‖^2)
    change mass (unfoldRows (Fin.castLEEmb hk.le) (gauge g w)) ≤ _
    rw [hs,← hs E]
    exact (ht.trans hv).trans (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · intro i
    change ∑ j, ‖gauge g w (slot E i,j)-1‖ ≤ _
    simp_rw [hg]
    exact (loss_line (hr (u i))).trans (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · intro j
    change ∑ i, ‖gauge g w (slot E i,j)-1‖ ≤ _
    simp_rw [hg]
    apply (sum_le_sum fun i _ ↦ (norm_sub_le_norm_sub_add_norm_sub _ (Z (i,j)) _).trans
      (add_le_add ((he i j).symm.le.trans (hx i)) le_rfl)).trans
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have ht : ∑ i, ‖Z (i,j)-1‖ ≤ (m:ℝ)/10^6 := loss_line (hc j)
    linarith [Nat.cast_nonneg (α := ℝ) m]

def cut (Z : Cell (n+1) → ℂ) (d j : Fin (n+1)) (x : Cell n) :=
  Z (skip d x.1,skip j x.2)

def skew (Z : Cell n → ℂ) :=
  Mesh.Spread Z (1/10^14) ∨ Mesh.Spread (Mesh.flip Z) (1/10^14)

theorem skip_hit {i j : Fin (n+1)} (h : i ≠ j) : ∃ l : Fin n, j = skip i l := by
  have hn : Equiv.swap 0 i j ≠ 0 := fun he ↦ h (by
    apply (Equiv.swap 0 i).injective; rw [he,Equiv.swap_apply_right])
  obtain ⟨l,hl⟩ := Fin.exists_succ_eq_of_ne_zero hn
  exact ⟨l,by rw [skip,hl,Equiv.swap_apply_self]⟩

theorem cut_lines (hn : 10^19 ≤ n) {Z : Cell (n+1) → ℂ} (hz : ∀ x, ‖Z x‖ = 1)
    (hl : ∀ i, least (row Z i)) (hv : mass Z ≤ 30000 * (n+1:ℕ))
    {d j : Fin (n+1)} (hs : ¬Mesh.Spread (cut Z d j) (1/10^14)) :
    ∀ i, d ≠ i → loss (row Z i) ≤ ((n+1:ℕ):ℝ)/10^12 := by
  have hp : 0 < n := by omega
  have hr : (10:ℝ)^19 ≤ n := by exact_mod_cast hn
  obtain ⟨l,_,hmin⟩ := exists_min_image univ (fun r ↦ loss (row Z (skip d r)))
    ⟨⟨0,hp⟩,mem_univ _⟩
  have hu : loss (row Z (skip d l)) ≤ 60000 := by
    have ht := sum_le_sum (s := univ) fun i hi ↦ hmin i hi
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    rw [mass,sum_skip d,Nat.cast_add,Nat.cast_one] at hv
    have hh : 0 ≤ loss (row Z d) := by unfold loss; positivity
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
    linarith
  intro i hi
  obtain ⟨r,rfl⟩ := skip_hit hi
  obtain ⟨t,ht,he⟩ := Mesh.aligned_of_not_spread hp (fun _ ↦ hz _) (by norm_num) hs r l
  let f (y) := ‖Z (skip d r,y)*t-Z (skip d l,y)‖
  have hb (y) : f y ≤ 2 := (norm_sub_le _ _).trans (by simp [hz,ht]; norm_num)
  have ha : ∑ y, (f y)^2 ≤ 4 + 2 * ((n:ℝ)*(1/10^14)) := by
    rw [sum_skip j]
    apply add_le_add (by nlinarith [hb j,show 0 ≤ f j from norm_nonneg _])
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ by
      change f (skip j i)^2 ≤ 2 * f (skip j i)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  apply (least_compare (y := row Z (skip d l)) (hl _) ht).trans
  change 2 * (∑ y, f y ^ 2) + _ ≤ _
  push_cast
  linarith

theorem skew_except (hn : 10^19 ≤ n) (hk : k+1 < n+1) {w : Array (n+1) k}
    (hw : ∀ x, ‖w x‖ = 1) {d : Fin (n+1)}
    (hd : slot (slotMap (Nat.le_of_succ_le hk.le)) d = none)
    {a b : Fin (n+1) → ℂ} (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (hs : ¬Smooth (Nat.le_of_succ_le hk.le) w) :
    let Z := rescale (unfoldRows (slotMap (Nat.le_of_succ_le hk.le)) w) a b
    (∀ i, least (row Z i)) → (∀ i, least (row (Mesh.flip Z) i)) →
    mass Z ≤ 30000 * (n+1:ℕ) →
    ∃ l, ∀ j, j ≠ l → skew (cut Z d j) := by
  intro Z hl hc hv
  have hz (x) : ‖Z x‖ = 1 := by simp [Z,rescale,unfoldRows,hw,ha,hb]
  by_contra! h
  obtain ⟨j,_,hj⟩ := h d
  obtain ⟨l,hne,hl'⟩ := h j
  have hr := cut_lines hn hz hl hv (not_or.mp hj).1
  have hf (i) (hi : ¬skew (cut Z d i)) :=
    cut_lines hn (Z := Mesh.flip Z) (fun x ↦ hz x.swap) hc
      ((mass_flip Z).le.trans hv) (d := i) (j := d) (not_or.mp hi).2
  apply hs
  apply compress_lines (by omega) hw ha hb hl hv
  · intro i
    by_cases he : d = i
    · subst i
      let E := slotMap (Nat.le_of_succ_le hk.le)
      have he : 1 < Fintype.card {x // slot E x = none} := by
        change 1 < freq (slot E) none
        rw [slot_count,copies]; omega
      obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp he
      have hu (r : {x // slot E x = none}) (h : d ≠ r.val) :=
        (shared_line ha (r.property.trans hd.symm) (hl d)).trans (hr _ h)
      by_cases hx : d = x.val
      · exact hu y (fun hy ↦ hxy (Subtype.ext (hx.symm.trans hy)))
      exact hu x hx
    exact hr i he
  · intro i
    by_cases he : j = i
    · exact hf l hl' i (he ▸ hne)
    exact hf j hj i he

end
end
end Sudoku.Rect.Stack
