module

public import Sudoku.RectangleView
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gluing two local gauges using a common clean column -/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h K : ℕ} {f : Placement m h} {s t : Symbol m} {ρ : ℝ} {z : Array m k}

private theorem align {x y a b c : ℂ} (hy : ‖y‖ = 1) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1)
    (hx : ‖x*a*b - 1‖ ≤ ρ) (ht : ‖y*a*c - 1‖ ≤ ρ) :
    ‖x * y⁻¹ * (b/c) - 1‖ ≤ 2*ρ := by
  have hu : ‖y*a*c‖ = 1 := by simp [hy,ha,hc]
  have hn : c ≠ 0 := norm_ne_zero_iff.mp (by simp [hc])
  have hm : y ≠ 0 := norm_ne_zero_iff.mp (by simp [hy])
  rw [← mul_one ‖_ - 1‖,← hu,← norm_mul,
    show (x*y⁻¹*(b/c)-1)*(y*a*c) = (x*a*b-1)-(y*a*c-1) by field_simp; ring]
  exact (norm_sub_le _ _).trans ((add_le_add hx ht).trans_eq (two_mul _).symm)

theorem anchor (hk : k+1 < m) (hu : ∀ e, ‖z e‖ = 1) (b : Fin k ↪ Allowed f s)
    (hl : ¬Mesh.Many ρ K (z ∘ view b)) :
    ∃ (D : Finset (Fin m)) (F : Finset (Index m k)),
      D.card ≤ K+1 ∧ cost F ≤ 2*K ∧ ∀ c ∉ D, ∃ v : Fin m → ℂ, (∀ j, ‖v j‖ = 1) ∧
        ∀ e ∉ F, permits f s e.2 → ‖z e * (z (e.1,c))⁻¹ * v e.2 - 1‖ ≤ 2*ρ := by
  unfold Mesh.Many at hl
  push Not at hl
  obtain ⟨a,d,ha,hd,ht⟩ := hl
  let T := univ.filter fun i ↦ ρ ≤ ‖rescale (z ∘ view b) a d i - 1‖
  have hT : T.card < K := lt_of_not_ge ht
  obtain ⟨F,hF,hg⟩ := exceptions_cost hk b T
  let S := univ.filter fun c ↦ permits f s c
  have hs : S.card = size f s := by
    rw [show S = univ.filter (permits f s) from rfl,← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.refl (Allowed f s))
  have he : Sᶜ.card ≤ 1 := by
    rw [card_compl,hs,Fintype.card_fin,size,allowed_card]
    split <;> omega
  let col (i : Cell (size f s)) := (number f s i.2).val
  refine ⟨Sᶜ ∪ T.image col,F,(card_union_le _ _).trans
    ((Nat.add_le_add he card_image_le).trans (by omega)),by omega,?_⟩
  intro c hc
  have hcs : c ∈ S := by simpa using (not_or.mp (mt mem_union.mpr hc)).1
  let j := (number f s).symm ⟨c,(mem_filter.mp hcs).2⟩
  let v (l : Fin m) := if hp : permits f s l then d ((number f s).symm ⟨l,hp⟩) / d j else 1
  refine ⟨v,fun l ↦ by unfold v; split <;> simp [hd],?_⟩
  intro e he hp
  obtain ⟨i,hi,rfl⟩ := hg e he hp
  have hj : (i.1,j) ∉ T := fun hh ↦ hc (mem_union_right _
    (mem_image.mpr ⟨(i.1,j),hh,by simp [col,j]⟩))
  have hx (u) (hu : u ∉ T) :
      ‖z (view b u) * a u.1 * d u.2 - 1‖ ≤ ρ :=
    (lt_of_not_ge fun h ↦ hu (mem_filter.mpr ⟨mem_univ _,h⟩)).le
  have hy := hx (i.1,j) hj
  rw [show view b (i.1,j) = ((view b i).1,c) by simp [view,j]] at hy
  rw [show v (view b i).2 = d i.2 / d j by
    unfold v
    rw [dite_eq_left hp]
    exact congrArg (fun l ↦ d l / d j) ((number f s).symm_apply_apply i.2)]
  exact align (hu _) (ha _) (hd _) (hx i hi) hy

theorem glue (hk : k+1 < m) (hu : ∀ e, ‖z e‖ = 1)
    (hK : 2*(K+1) < m) (hL : 4*K ≤ Mesh.cutoff m) (hr : 2*ρ ≤ Mesh.radius m)
    (b : Fin k ↪ Allowed f s) (d : Fin k ↪ Allowed f t)
    (hs : ¬Mesh.Many ρ K (z ∘ view b)) (ht : ¬Mesh.Many ρ K (z ∘ view d))
    (hc : ∀ c, permits f s c ∨ permits f t c) : z ∈ region m k := by
  obtain ⟨D,F,hD,hF,ha⟩ := anchor hk hu b hs
  obtain ⟨E,G,hE,hG,hb⟩ := anchor hk hu d ht
  obtain ⟨c,_,hh⟩ := exists_mem_notMem_of_card_lt_card
    (show (D ∪ E).card < (univ : Finset (Fin m)).card by
      rw [card_univ,Fintype.card_fin]; have := card_union_le D E; omega)
  obtain ⟨u,hu',ha'⟩ := ha c fun h ↦ hh (mem_union_left _ h)
  obtain ⟨v,hv,hb'⟩ := hb c fun h ↦ hh (mem_union_right _ h)
  let w (i : Fin m) := if permits f s i then u i else v i
  have hw (i) : ‖w i‖ = 1 := by unfold w; split <;> simp [hu',hv]
  let a : Line m k → ℂ := Sum.elim (fun r ↦ (z (r,c))⁻¹) w
  have he (e) : gauge a z e = z e * (z (e.1,c))⁻¹ * w e.2 := by
    simp only [gauge,Fintype.prod_sum_type,through,a,Sum.elim_inl,Sum.elim_inr,mul_assoc]
    rw [prod_eq_single e.1,prod_eq_single e.2]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  have hx (e) : ‖gauge a z e‖ = 1 := by simp [he,hu,hw]
  refine ⟨a,fun l ↦ norm_ne_zero_iff.mp ?_,hx,F ∪ G,?_,?_,fun e _ ↦ by rw [hx]; norm_num⟩
  · cases l <;> simp [a,hu,hw]
  · have hl : cost (F ∪ G) + cost (F ∩ G) = cost F + cost G :=
      sum_union_inter
    omega
  · intro e h
    rw [he]
    apply le_trans _ hr
    by_cases hp : permits f s e.2
    · rw [show w e.2 = u e.2 from ite_eq_left hp]
      exact ha' e (fun h' ↦ h (mem_union_left _ h')) hp
    rw [show w e.2 = v e.2 from ite_eq_right hp]
    exact hb' e (fun h' ↦ h (mem_union_right _ h')) ((hc _).resolve_left hp)

end
end
end Sudoku.Rect
