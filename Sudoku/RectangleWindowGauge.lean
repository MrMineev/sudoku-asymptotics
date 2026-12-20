module

public import Sudoku.RectangleWindowPhase
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An energy-minimizing gauge for the unfolded phases -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Network Pinning
open scoped Classical
noncomputable section
variable {m k : ℕ} {Z : Cell m → ℂ}

def loss (x : Fin m → ℂ) := ∑ i, ‖x i - 1‖^2
def row (Z : Cell m → ℂ) (i : Fin m) (j : Fin m) := Z (i,j)
def least (x : Fin m → ℂ) := ∀ t : ℂ, ‖t‖ = 1 → loss x ≤ loss (fun i ↦ x i * t)
def mass (Z : Cell m → ℂ) := ∑ i, loss (row Z i)

theorem mass_flip (Z : Cell m → ℂ) : mass (Mesh.flip Z) = mass Z := sum_comm

theorem loss_min {a b : Fin m → ℂ}
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (h : ∀ p q : Fin m → ℂ, (∀ i, ‖p i‖ = 1) → (∀ i, ‖q i‖ = 1) →
      mass (rescale Z a b) ≤ mass (rescale Z p q)) (i : Fin m) :
    least (row (rescale Z a b) i) := by
  intro t ht
  let c := Function.update a i (a i*t)
  have hc (j) : ‖c j‖ = 1 := by
    by_cases hj : j = i <;> simp [c,hj,ha,ht]
  have he := h c b hc hb
  rw [mass,mass,← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j ↦ loss (row (rescale Z c b) j)) (mem_univ i)] at he
  have hf : (∑ j ∈ univ.erase i, loss (row (rescale Z c b) j)) =
      ∑ j ∈ univ.erase i, loss (row (rescale Z a b) j) := by
    apply sum_congr rfl
    intro j hj
    simp [loss,row,rescale,c,ne_of_mem_erase hj]
  rw [hf,add_le_add_iff_right] at he
  apply he.trans_eq
  apply congrArg loss
  funext j
  simp [row,rescale,c]; ring

private theorem compact_units (m : ℕ) :
    IsCompact {a : Fin m → ℂ | ∀ i, ‖a i‖ = 1} := by
  have h : {a : Fin m → ℂ | ∀ i, ‖a i‖ = 1} =
      Set.pi Set.univ (fun _ : Fin m ↦ Metric.sphere (0:ℂ) 1) := by
    ext; simp [Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere _ _

private theorem continuous_mass (Z : Cell m → ℂ) :
    Continuous (fun p : (Fin m → ℂ) × (Fin m → ℂ) ↦ mass (rescale Z p.1 p.2)) := by
  unfold mass loss row rescale
  fun_prop

theorem minimum_mass (Z : Cell m → ℂ) :
    ∃ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) ∧ (∀ i, ‖b i‖ = 1) ∧
      (∀ p q : Fin m → ℂ, (∀ i, ‖p i‖ = 1) → (∀ i, ‖q i‖ = 1) →
        mass (rescale Z a b) ≤ mass (rescale Z p q)) := by
  have hs := compact_units m
  have h₁ : ∀ i, ‖(1 : Fin m → ℂ) i‖ = 1 := by simp
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,h⟩ := (hs.prod hs).exists_isMinOn
    ⟨(1,1),h₁,h₁⟩ (continuous_mass Z).continuousOn
  exact ⟨a,b,ha,hb,fun p q hp hq ↦ h (a := (p,q)) ⟨hp,hq⟩⟩

theorem optimal (Z : Cell m → ℂ) :
    ∃ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) ∧ (∀ i, ‖b i‖ = 1) ∧
      (∀ p q : Fin m → ℂ, (∀ i, ‖p i‖ = 1) → (∀ i, ‖q i‖ = 1) →
        mass (rescale Z a b) ≤ mass (rescale Z p q)) ∧
      (∀ i, least (row (rescale Z a b) i)) ∧
      (∀ i, least (row (Mesh.flip (rescale Z a b)) i)) := by
  obtain ⟨a,b,ha',hb',hm⟩ := minimum_mass Z
  refine ⟨a,b,ha',hb',hm,loss_min (Z := Z) ha' hb' hm,?_⟩
  have hflip (p q) : Mesh.flip (rescale Z p q) = rescale (Mesh.flip Z) q p := by
    funext e; simp [Mesh.flip,rescale]; ring
  rw [hflip]
  apply loss_min (Z := Mesh.flip Z) hb' ha'
  intro p q hp hq
  rw [← hflip,← hflip,mass_flip,mass_flip]
  exact hm q p hq hp

theorem least_compare {x y : Fin m → ℂ} (hx : least x) {t : ℂ} (ht : ‖t‖ = 1) :
    loss x ≤ 2 * (∑ j, ‖x j * t - y j‖^2) + 2 * loss y := by
  apply (hx t ht).trans
  rw [loss,loss,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ (y i) _) 2).trans
  linarith [sq_nonneg (‖x i*t-y i‖ - ‖y i-1‖)]

theorem loss_line {x : Fin m → ℂ} (hx : loss x ≤ (m:ℝ)/10^12) :
    ∑ j, ‖x j-1‖ ≤ (m:ℝ)/10^6 := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j ↦ ‖x j-1‖)).trans
  rw [card_univ,Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans_eq (by ring)

theorem gauge_mass (hm : 2 ≤ m) (hz : ∀ e, ‖Z e‖ = 1)
    {u v : Fin (m-1) ↪ Fin m} (hd : Masking.decay (Pinning.block Z u v) < 40)
    {a b : Fin m → ℂ}
    (h : ∀ p q : Fin m → ℂ, (∀ i, ‖p i‖ = 1) → (∀ i, ‖q i‖ = 1) →
      mass (rescale Z a b) ≤ mass (rescale Z p q)) :
    mass (rescale Z a b) ≤ 30000 * m := by
  obtain ⟨p,q,hp,hq,he⟩ := block_gauge hz u v
  apply (h _ _ hp hq).trans
  have hm' : 0 < m := by omega
  have hv := extend_deviation hm' (show ∀ e, ‖rescale Z p q e‖ = 1 by
    simp [rescale,hz,hp,hq]) he
  rw [show m-(m-1) = 1 by omega,Nat.cast_one] at hv
  exact (div_le_iff₀ (by positivity : (0:ℝ) < m)).mp
    (show deviation (rescale Z p q) ≤ 30000 by linarith)

end
end
end Sudoku.Rect.Stack
