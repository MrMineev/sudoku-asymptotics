module

public import Sudoku.RectangleNormalization
public import Sudoku.RectanglePermanent
public import Sudoku.MeanFlatness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sparse exceptions in rectangular phase arrays

Count each exceptional dummy entry once per copy. For both the large table
matrix and every available-letter matrix, each line then sees at most twice
the weighted exceptional fraction.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h K : ℕ} {ρ : ℝ} {z : Array m k}

def copies (m : ℕ) {k : ℕ} : Option (Fin k) → ℕ
  | none => m-k
  | some _ => 1

def cost (F : Finset (Index m k)) := ∑ e ∈ F, copies m e.1

def Disc (ρ : ℝ) (K : ℕ) (z : Array m k) : Prop :=
  ∃ F : Finset (Index m k), cost F ≤ K ∧ (∀ e ∉ F, ‖z e - 1‖ ≤ ρ) ∧
    (∀ e ∈ F, ‖z e‖ ≤ 2)

variable {A I J : Type} [Fintype A]

theorem freq_map_le [DecidableEq I] [DecidableEq J] (x : A → I) (p : I → J) (i : I) :
    freq x i ≤ freq (p ∘ x) (p i) := by
  rw [freq_sum,freq_sum]
  apply sum_le_sum
  intro s _
  by_cases he : x s = i <;> simp [he]

theorem freq_label [DecidableEq I] {d : I → ℕ} (a : A ≃ Slots d) (i : I) :
    freq (label a) i = d i :=
  (Fintype.card_congr (sort a i)).trans (Fintype.card_fin _)

def Controlled (m : ℕ) (r : A → Option (Fin k)) (c : A → Fin m) :=
  (∀ i, m * freq r i ≤ 2 * Fintype.card A * copies m i) ∧
  (∀ j, m * freq c j ≤ 2 * Fintype.card A)

theorem Disc.line (hz : Disc ρ K z) (hm : 0 < m) (hr : 0 ≤ ρ)
    (x : A → Index m k) (hx : ∀ e, m * freq x e ≤ 2 * Fintype.card A * copies m e.1) :
    ∑ a, ‖z (x a) - 1‖ ≤ (Fintype.card A : ℝ) * (ρ + 6*K/m) := by
  obtain ⟨F,hF,hn,hb⟩ := hz
  have he : m * (∑ e ∈ F, freq x e) ≤ 2 * Fintype.card A * K := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ hF)
    simp only [cost,mul_sum]
    exact sum_le_sum fun e _ ↦ hx e
  have ha (a : A) : ‖z (x a) - 1‖ ≤ ρ + 3 * ∑ e ∈ F, if x a = e then (1 : ℝ) else 0 := by
    by_cases hf : x a ∈ F
    · simp only [sum_ite_eq,ite_eq_left hf]
      have ht := norm_sub_le (z (x a)) 1
      rw [norm_one] at ht
      linarith [hb _ hf]
    · simpa [hf] using hn _ hf
  refine (sum_le_sum (fun a _ ↦ ha a)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_comm,mul_add]
  apply add_le_add_right
  have ht : (m : ℝ) * (∑ e ∈ F, ∑ a, if x a = e then (1 : ℝ) else 0) ≤
      2 * Fintype.card A * K := by
    simpa only [freq_sum,Nat.cast_mul,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr he
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < m)).mpr
  linarith

theorem finite_nonzero [DecidableEq A] (B : Matrix A A ℂ)
    (hr : ∀ i, ∑ j, ‖B i j - 1‖ ≤ (Fintype.card A : ℝ)/4096)
    (hc : ∀ j, ∑ i, ‖B i j - 1‖ ≤ (Fintype.card A : ℝ)/4096) : B.permanent ≠ 0 := by
  let e := (Fintype.equivFin A).symm
  have he : (B.submatrix e e).permanent = B.permanent := by
    rw [Matrix.permanent,Matrix.permanent,← Equiv.sum_comp e.permCongr
      (fun σ ↦ ∏ s, B (σ s) s)]
    apply sum_congr rfl
    intro σ _
    rw [← Equiv.prod_comp e (fun s ↦ B (e.permCongr σ s) s)]
    simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,Matrix.submatrix_apply]
  rw [← he]
  exact permanent_ne_zero_of_means
    (fun i ↦ (Equiv.sum_comp e (fun j ↦ ‖B (e i) j - 1‖)).trans_le (hr _))
    (fun j ↦ (Equiv.sum_comp e (fun i ↦ ‖B i (e j) - 1‖)).trans_le (hc _))

theorem Disc.permanent [DecidableEq A] (hz : Disc ρ K z) (hm : 0 < m) (hk : k < m)
    (hr : 0 ≤ ρ) (hs : ρ + 6*K/m ≤ 1/4096)
    {r : A → Option (Fin k)} {c : A → Fin m} (h : Controlled m r c) :
    (Matrix.of fun i j ↦ z (r j,c i)).permanent ≠ 0 := by
  have hl : (Fintype.card A : ℝ) * (ρ + 6*K/m) ≤ (Fintype.card A : ℝ)/4096 := by
    exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans_eq (mul_one_div _ _)
  apply finite_nonzero
  · intro i
    apply le_trans (hz.line hm hr (fun j ↦ (r j,c i)) _) hl
    intro e
    exact (Nat.mul_le_mul_left _ (freq_map_le _ Prod.fst e)).trans (h.1 e.1)
  · intro j
    apply le_trans (hz.line hm hr (fun i ↦ (r j,c i)) _) hl
    intro e
    have hp : 0 < copies m e.1 := by cases e.1 <;> simp [copies,hk]
    exact (Nat.mul_le_mul_left _ (freq_map_le _ Prod.snd e)).trans
      ((h.2 e.2).trans (Nat.le_mul_of_pos_right _ hp))

theorem controlled_table (hh : h < m) (hk : k < m) :
    Controlled m (label (rowEquiv hh hk)) (label (colEquiv hh hk)) := by
  have ht : m^2 ≤ 2 * (m^2-h) := by
    by_cases hm : m = 1
    · subst m; simp [show h = 0 by omega]
    have := Nat.mul_le_mul_left m (show 2 ≤ m by omega)
    rw [sq]; omega
  constructor
  · intro i
    rw [freq_label,Fintype.card_fin]
    have hb : rows m k h i ≤ m^2 * copies m i := by
      cases i with
      | some j => simp [rows,deg,target,copies,sq]
      | none =>
        simp only [rows,deg,target,copies,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
          sq,mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    refine (Nat.mul_le_mul_left _ hb).trans ?_
    refine (Nat.mul_le_mul_left m (Nat.mul_le_mul_right (copies m i) ht)).trans_eq ?_
    unfold volume; ring
  · intro j
    rw [freq_label,Fintype.card_fin,cols,target_col hh hk]
    exact Nat.le_mul_of_pos_left _ (by decide)

theorem freq_slot (b : Fin k ↪ A) (i : Fin k) : freq (slot b) (some i) = 1 := by
  rw [freq_sum]
  simp [slot_some]

theorem freq_none (b : Fin k ↪ A) :
    freq (slot b) none = Fintype.card A - k := by
  have he : ∑ i, freq (slot b) i = Fintype.card A := by
    simp only [freq_sum]
    rw [sum_comm]
    simp
  rw [Fintype.sum_option] at he
  simp only [freq_slot,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
  omega

theorem controlled_symbol (hm : 2 ≤ m) {f : Placement m h} {s : Symbol m}
    (b : Fin k ↪ Allowed f s) : Controlled m (slot b) Subtype.val := by
  have he : Fintype.card (Allowed f s) ≤ m ∧ m ≤ 2 * Fintype.card (Allowed f s) := by
    rw [allowed_card]; split <;> omega
  constructor
  · intro i
    have ht : freq (slot b) i ≤ copies m i := by
      cases i with
      | none => rw [freq_none,copies]; omega
      | some j => rw [freq_slot,copies]
    exact Nat.mul_le_mul he.2 ht
  · intro c
    have hc : freq (Subtype.val : Allowed f s → Fin m) c ≤ 1 := by
      apply Fintype.card_le_one_iff.mpr
      intro a d
      exact Subtype.ext (Subtype.ext (a.property.trans d.property.symm))
    exact (Nat.mul_le_mul_left _ hc).trans ((mul_one m).le.trans he.2)

theorem Disc.nonzero (hz : Disc ρ K z) (hm : 2 ≤ m) (hh : h < m) (hk : k < m)
    (hr : 0 ≤ ρ) (hs : ρ + 6*K/m ≤ 1/4096) (f : Placement m h) :
    generating f z ≠ 0 ∧ psi h z ≠ 0 := by
  obtain ⟨b,hb⟩ := generating_permanents hk f z
  rw [hb,psi_eq hh hk]
  exact ⟨prod_ne_zero_iff.mpr fun s _ ↦ div_ne_zero
    (hz.permanent (by omega) hk hr hs (controlled_symbol hm (b s))) (factorial_ne _),
    div_ne_zero (hz.permanent (by omega) hk hr hs (controlled_table hh hk)) (factorial_ne _)⟩

end
end
end Sudoku.Rect
