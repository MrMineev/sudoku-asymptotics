module

public import Sudoku.RectangleGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paying for the symbols that miss a single column

All full views and all but at most one class of restricted views have many
outliers. Give a full view weight `m-1` and a surviving restricted view
weight `m`. The weights add to exactly `m²(m-1)`.
-/

namespace Sudoku.Rect
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m k h K : ℕ} {f : Placement m h} {ρ : ℝ} {z : Array m k}

theorem common_column (hk : k+1 < m) (hu : ∀ e, ‖z e‖ = 1)
    (hK : 2*(K+1) < m) (hL : 4*K ≤ Mesh.cutoff m) (hr : 2*ρ ≤ Mesh.radius m)
    (b : Draw f k) (hz : z ∉ region m k) :
    ∃ c, ∀ s, permits f s c → Mesh.Many ρ K (z ∘ view (b s)) := by
  by_cases he : ∀ s, Mesh.Many ρ K (z ∘ view (b s))
  · exact ⟨⟨0,by omega⟩,fun s _ ↦ he s⟩
  push Not at he
  obtain ⟨t,ht⟩ := he
  have hx : ∃ p, f p = t := by
    by_contra hn
    exact hz (glue hk hu hK hL hr (b t) (b t) ht ht fun _ ↦
      Or.inl fun p h ↦ (hn ⟨p,h⟩).elim)
  obtain ⟨p,rfl⟩ := hx
  refine ⟨p.2,fun s hs ↦ by_contra fun hn ↦ hz (glue hk hu hK hL hr (b (f p))
    (b s) ht hn ?_)⟩
  intro c
  by_cases hc : c = p.2
  · exact Or.inr (hc.symm ▸ hs)
  exact Or.inl fun u h ↦ by obtain rfl := f.injective h; exact hc

def share (f : Placement m h) (s : Symbol m) :=
  if s ∈ Set.range f then m else m-1

theorem share_sum (hh : h < m) (f : Placement m h) (c : Fin m) :
    (∑ s ∈ univ.filter (fun s ↦ permits f s c), share f s) = m^2*(m-1) := by
  let S := univ.filter (fun s ↦ permits f s c)
  let T := univ.filter (fun s ↦ s ∉ Set.range f)
  have hs : S.card = m^2-h := by simpa [S] using available f c
  have ht : T.card = m^2-m*h := by
    rw [show T = (univ.image f)ᶜ by ext; simp [T,Set.mem_range],card_compl,
      card_image_of_injective _ f.injective]
    simp [Symbol,mul_comm]
  have hu : T ⊆ S := by
    intro s hs
    exact mem_filter.mpr ⟨mem_univ _,fun p h ↦ ((mem_filter.mp hs).2 ⟨p,h⟩).elim⟩
  have he : (∑ s ∈ S, share f s) + T.card = S.card * m := by
    rw [show T.card = ∑ s ∈ S, if s ∈ T then 1 else 0 by simp [inter_eq_right.mpr hu],
      ← sum_add_distrib,show S.card * m = ∑ _s ∈ S, m by simp]
    apply sum_congr rfl
    intro s _
    by_cases hx : s ∈ Set.range f
    · have ha : s ∉ T := fun h ↦ (mem_filter.mp h).2 hx
      rw [share,ite_eq_left hx,ite_eq_right ha,add_zero]
    · have ha : s ∈ T := mem_filter.mpr ⟨mem_univ _,hx⟩
      rw [share,ite_eq_right hx,ite_eq_left ha,Nat.sub_add_cancel (by omega)]
  rw [hs,ht,Nat.sub_mul,Nat.mul_comm h,mul_comm (m^2) m] at he
  rw [Nat.mul_sub,Nat.mul_one,mul_comm (m^2) m]
  have hm : m*h ≤ m^2 := by rw [sq]; gcongr
  have hx : m^2 ≤ m*m^2 := Nat.le_mul_of_pos_left _ (by omega)
  change ∑ s ∈ S, share f s = _
  omega

def viewTail (b : Draw f k) (ρ : ℝ) (K : ℕ) (z : Array m k) (s : Symbol m) :=
  {w | Mesh.Many ρ K w}.indicator (fun w ↦ ‖Sudoku.integrand w‖) (z ∘ view (b s))

theorem outer_floor (hh : h < m) (hk : k+1 < m) (hu : ∀ e, ‖z e‖ = 1)
    (hK : 2*(K+1) < m) (hL : 4*K ≤ Mesh.cutoff m) (hr : 2*ρ ≤ Mesh.radius m)
    (b : Draw f k) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    (region m k)ᶜ.indicator (fun w ↦ ∏ s, max ‖factor f s w‖ δ) z ≤
      δ^((m-1)^2) + ∑ s, viewTail b ρ K z s := by
  have hn (s) : 0 ≤ viewTail b ρ K z s := Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
  let D := δ^((m-1)^2) + ∑ s, viewTail b ρ K z s
  have hd : 0 ≤ D := add_nonneg (by positivity) (sum_nonneg fun s _ ↦ hn s)
  by_cases hz : z ∈ region m k
  · rw [Set.indicator_of_notMem (by simpa using hz)]
    exact hd
  obtain ⟨c,hc⟩ := common_column hk hu hK hL hr b hz
  have hl (s) : max ‖factor f s z‖ δ ≤ 1 := by
    refine max_le ?_ hδ'
    rw [← view_modulus (b s)]
    exact Mesh.modulus_le fun _ ↦ hu _
  let S := univ.filter fun s ↦ permits f s c
  have ht (s) (hs : s ∈ S) : max ‖factor f s z‖ δ ^ (m^2*(m-1)) ≤ D ^ share f s := by
    have hv : max ‖factor f s z‖ δ ^ (size f s ^ 2) ≤ D := by
      rcases max_choice ‖factor f s z‖ δ with he|he
      swap
      · rw [he]
        apply le_add_of_le_of_nonneg _ (sum_nonneg fun s _ ↦ hn s)
        apply pow_le_pow_of_le_one hδ hδ'
        exact Nat.pow_le_pow_left (by unfold size; rw [allowed_card]; split <;> omega) _
      rw [he]
      apply le_add_of_nonneg_of_le (by positivity)
      apply le_trans _ (single_le_sum (fun s _ ↦ hn s) (mem_univ s))
      rw [viewTail,Set.indicator_of_mem (show z ∘ view (b s) ∈ {w | Mesh.Many ρ K w}
        from hc s (mem_filter.mp hs).2),Mesh.modulus_pow (z := z ∘ view (b s)) (fun e ↦ hu _),
        view_modulus]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hv (share f s))
    rw [← pow_mul]
    apply pow_le_pow_of_le_one (by positivity) (hl s)
    rw [size,allowed_card,share]
    split
    · rw [sq,sq,mul_comm _ m,← mul_assoc]
      gcongr; omega
    · exact le_rfl
  rw [Set.indicator_of_mem (Set.mem_compl hz)]
  apply le_trans (b := ∏ s ∈ S, max ‖factor f s z‖ δ)
  · rw [← prod_mul_prod_compl S]
    exact mul_le_of_le_one_right (prod_nonneg fun _ _ ↦ by positivity)
      (prod_le_one₀ (fun _ _ ↦ by positivity) (fun s _ ↦ hl s))
  apply le_of_pow_le_pow_left₀ (show m^2*(m-1) ≠ 0 from
    mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)) hd
  rw [← prod_pow]
  apply (prod_le_prod₀ (fun _ _ ↦ by positivity) ht).trans_eq
  rw [prod_pow_eq_pow_sum,share_sum hh]

theorem outer_product (hh : h < m) (hk : k+1 < m) (hu : ∀ e, ‖z e‖ = 1)
    (hK : 2*(K+1) < m) (hL : 4*K ≤ Mesh.cutoff m) (hr : 2*ρ ≤ Mesh.radius m)
    (b : Draw f k) :
    (region m k)ᶜ.indicator (fun w ↦ ‖integrand f w‖) z ≤ ∑ s, viewTail b ρ K z s := by
  have he : ‖monomial z (target m k h)‖ = 1 := by simp [monomial,norm_prod,hu]
  have ht := outer_floor hh hk hu hK hL hr b le_rfl (zero_le_one' ℝ)
  simpa only [Set.indicator,integrand,norm_div,he,div_one,generating_product,norm_prod,
    max_eq_left (norm_nonneg _),zero_pow (pow_ne_zero 2 (by omega : m-1 ≠ 0)),zero_add] using ht

end
end
end Sudoku.Rect
