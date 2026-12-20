module

public import Sudoku.RectangleFar
public import Sudoku.CompressedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A symbol's restricted square as a compressed mesh -/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {s : Symbol m}

abbrev size (f : Placement m h) (s : Symbol m) := Fintype.card (Allowed f s)

def number (f : Placement m h) (s : Symbol m) : Fin (size f s) ≃ Allowed f s :=
  (Fintype.equivFin _).symm

def view (b : Fin k ↪ Allowed f s) (e : Cell (size f s)) : Index m k :=
  (slot b (number f s e.1), (number f s e.2).val)

theorem view_modulus (b : Fin k ↪ Allowed f s) (z : Array m k) :
    Mesh.modulus (z ∘ view b) = ‖factor f s z‖ := by
  let a := number f s
  have hp : (permMatrix (z ∘ view b)).permanent = (expanded b z).permanent := by
    rw [Matrix.permanent,Matrix.permanent,← Equiv.sum_comp a.permCongr
      (fun σ ↦ ∏ i, expanded b z (σ i) i)]
    apply sum_congr rfl
    intro σ _
    rw [← Equiv.prod_comp a (fun i ↦ expanded b z (a.permCongr σ i) i)]
    simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    rfl
  rw [Mesh.modulus,hp,factor_eq b,norm_div,Complex.norm_natCast]

theorem view_sum (b : Fin k ↪ Allowed f s) (g : Index m k → ℝ) :
    ∑ i, g (view b i) = ∑ e, mult b e * g e := by
  rw [Fintype.sum_prod_type,sum_comm,← grouped b,← Equiv.sum_comp (number f s)]
  exact sum_congr rfl fun i _ ↦ Equiv.sum_comp (number f s)
    (fun j ↦ g (slot b j,(number f s i).val))

theorem view_surj (hk : k+1 < m) (b : Fin k ↪ Allowed f s) (e : Index m k)
    (he : permits f s e.2) : ∃ i, view b i = e := by
  have hp : (0:ℝ) < copies m e.1 := by
    exact_mod_cast (show 0 < copies m e.1 by cases e.1 <;> simp [copies]; omega)
  by_contra! hn
  let g (x : Index m k) : ℝ := if x = e then 1 else 0
  have ht := view_sum b g
  simp [g,hn] at ht
  linarith [mult_lower hk b e he]

theorem view_rank (hk : k+1 < m) (b : Fin k ↪ Allowed f s) : k * m ≤ Mesh.rank (view b) := by
  let g (x : Option (Fin k) × Allowed f s) : Index m k := (x.1,x.2.val)
  have hi : Function.Injective g := by
    rintro ⟨i,c⟩ ⟨j,d⟩ he
    simp [g,Subtype.ext_iff] at he ⊢
    exact he
  have hs : univ.image g ⊆ univ.image (view b) := by
    intro e he
    obtain ⟨⟨i,c⟩,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj⟩ := view_surj hk b (i,c.val) c.property
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  apply le_trans _ (card_le_card hs)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin,allowed_card]
  split
  · rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul,one_mul]; omega
  · gcongr; omega

theorem exceptions_cost (hk : k+1 < m) (b : Fin k ↪ Allowed f s)
    (T : Finset (Cell (size f s))) :
    ∃ F : Finset (Index m k), cost F ≤ 2*T.card ∧
      ∀ e ∉ F, permits f s e.2 → ∃ i ∉ T, view b i = e := by
  let F := univ.filter fun e ↦ permits f s e.2 ∧ ¬ ∃ i ∉ T, view b i = e
  refine ⟨F,?_,fun e he hp ↦ by_contra fun hn ↦ he (mem_filter.mpr ⟨mem_univ _,hp,hn⟩)⟩
  let g (e : Index m k) : ℝ := if e ∈ F then 1 else 0
  have ht : (∑ i, g (view b i)) ≤ T.card := by
    trans ∑ i, if i ∈ T then (1:ℝ) else 0
    · apply sum_le_sum
      intro i _
      by_cases hi : i ∈ T
      · simp [g,hi]; split <;> norm_num
      have hn : view b i ∉ F := fun h ↦ (mem_filter.mp h).2.2 ⟨i,hi,rfl⟩
      simp [g,hi,hn]
    · simp
  rw [view_sum] at ht
  have he : (∑ e, mult b e * g e) = ∑ e ∈ F, mult b e := by simp [g]
  rw [he] at ht
  have hl := sum_le_sum (s := F) fun e he ↦ mult_lower hk b e (mem_filter.mp he).2.1
  rw [← mul_sum] at hl
  unfold cost
  exact_mod_cast hl.trans (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))

end
end
end Sudoku.Rect
