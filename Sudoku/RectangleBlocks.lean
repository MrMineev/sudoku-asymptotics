module

public import Sudoku.RectanglePrivate
import Mathlib.Tactic.Ring

/-! # Contract nonpairs first, preserving the square pair network on the remaining symbols -/

namespace Sudoku.Rect.Stack.Masks
@[expose] public section
open Finset Real Network Network.Letters Network.Disc
open SymbolAction (Positions)
open scoped Classical
noncomputable section
variable {m k T : ℕ} {p : Mask m} {d : Fin m} {R : Sheet m} {A B : Positions m}
  {z : Array m k} {δ : ℝ}

def budget (p : Mask m) (s : Symbol m) := Stack.allowance m (Network.active p s).card

def billOn (p : Mask m) (A : Positions m) :=
  ∏ s ∈ A, (2 * √(budget p s))^(Network.active p s).card

theorem billOn_nn (p : Mask m) (A : Positions m) : 0 ≤ billOn p A :=
  prod_nonneg fun _ _ ↦ by positivity

def net (p : Mask m) (w : Symbol m → Fin m → ℝ) (d : Fin m) (A : Positions m) (R : Sheet m) :=
  ∑ v ∈ cube (fun _ ↦ d) A, score (Network.active p) w A v * rowsValue R v

theorem split_net (h : Disjoint A B) (w : Symbol m → Fin m → ℝ) :
    net p w d (A ∪ B) R =
      ∑ v ∈ cube (fun _ ↦ d) B, score (Network.active p) w B v *
        net p w d A (pieceRows d A R v) := by
  rw [net,split_cube h]
  apply sum_congr rfl
  intro v _
  rw [net,mul_sum]
  apply sum_congr rfl
  intro u hu
  have he : rowsValue R (mix A u v) = rowsValue (pieceRows d A R v) u := by
    apply prod_congr rfl
    intro i _
    have hk : (fun t ↦ u t i) ∈ cube d A :=
      mem_cube.mpr fun t ht ↦ congrFun (mem_cube.mp hu t ht) i
    rw [pieceRows,part,ite_eq_left hk]
    congr 1
    funext t
    by_cases ht : t ∈ A <;> simp [mix,ht]
  rw [he,score,prod_union h,← mul_assoc]
  apply congrArg (· * _)
  rw [mul_comm]
  unfold score
  apply congrArg₂ (· * ·)
  · exact prod_congr rfl fun t ht ↦ by simp [mix,disjoint_right.mp h ht]
  exact prod_congr rfl fun t ht ↦ by simp [mix,ht]

theorem reduce_net (h : Disjoint A B) {w : Symbol m → Fin m → ℝ}
    (hw : ∀ s y, 0 ≤ w s y)
    (hb : ∀ s, ((Network.active p s).card:ℝ) + ∑ y, (w s y)^2 ≤ budget p s)
    (hr : ∀ i u, 0 ≤ R i u) (hp : Supported d (Network.active p) (A ∪ B) R) :
    net p w d (A ∪ B) R ≤ billOn p A * net p w d B (residual d A B R) := by
  rw [split_net h]
  conv_rhs => rw [net,mul_sum]
  apply sum_le_sum
  intro v hv
  have he : rowsValue (residual d A B R) v =
      ∏ i, rowSize d A (pieceRows d A R v i) := by
    exact prod_congr rfl fun i _ ↦ ite_eq_left (mem_cube.mpr fun t ht ↦
      congrFun (mem_cube.mp hv t ht) i)
  rw [he,mul_left_comm (billOn p A)]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ ↦ solo_nonneg (hw _) _ _)
  apply tensor_cube hw _ (piece_support hp v) hb
  intro i u
  unfold pieceRows part
  split
  · exact hr _ _
  exact le_rfl

theorem pair_net (hk : k ≤ m) (hz : Network.Disc.Good (1 : Cell m → ℂ))
    (hB : ∀ s ∈ B, (Network.active p s).card = 2)
    (hd : 0 ≤ δ) (hb : 16 * (T:ℝ) ≤ m * δ^2)
    (I : Finset (Fin m)) (hI : I ⊆ candidates T p) (hi : Independent p I)
    (hr : ∀ i u, 0 ≤ R i u) (hp : Supported d (Network.active p) B R)
    (hl : ∀ i ∈ I, p i ⊆ B ∧ R i = leg d (p i)) :
    net p (awards hk z p) d B R ≤ δ ^ I.card * (billOn p B * ∏ i, rowSize d B (R i)) := by
  have he : net p (awards hk z p) d B R = network 1 p d B R := by
    apply sum_congr rfl
    intro v _
    apply congrArg (· * rowsValue R v)
    apply prod_congr rfl
    intro s hs
    rw [show awards hk z p s = tickets 1 p s by
      funext y; simp [awards,award,tickets,prize,hB s hs]]
  have hu : billOn p B = pay p B := by
    apply prod_congr rfl
    intro s hs
    simp [budget,Stack.allowance,fee,reserve,hB s hs]
  rw [he,hu]
  exact hz.blocks hd hb I hI hi hr hp hl

theorem pair_reference (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m) :
    Network.Disc.Good (1 : Cell m → ℂ) := by
  have hr : 0 < Mesh.radius m := by
    have hg' : 0 < Mesh.growth m := lt_of_lt_of_le (by norm_num) hg
    unfold Mesh.radius
    positivity
  have ht := good_freeze hm hg (F := ∅) (by simp [Mesh.cutoff])
    (u := 1) (z := 1) (by simp) (fun _ ↦ Metric.mem_ball_self (by positivity))
  rwa [show Mesh.freeze (m := m) ∅ 1 1 = 1 by funext e; simp [Mesh.freeze]] at ht

theorem saved_net (hm : 2 ≤ m) (hg : 10^16 ≤ Mesh.growth m) (hk : k ≤ m)
    (hz : Rect.Disc (64*Mesh.radius m) (Mesh.cutoff m) z)
    (hd : 0 ≤ δ) (hb : 16 * (T:ℝ) ≤ m * δ^2)
    (I : Finset (Fin m)) (hI : I ⊆ candidates T p) (hi : Independent p I) (d : Fin m) :
    ∑ u : Words m, factors p (awards hk z p) u * (∏ i, leg d (p i) (u i)) ≤
      δ ^ I.card * (billOn p univ * Letters.rowCost d p) := by
  let L : Sheet m := fun i ↦ leg d (p i)
  let B := univ.filter fun s ↦ (Network.active p s).card = 2
  let A := univ \ B
  have h : Disjoint A B := sdiff_disjoint
  have he : A ∪ B = univ := sdiff_union_of_subset (subset_univ _)
  have hp : Supported d (Network.active p) (A ∪ B) L := by
    intro t _ i ht u hu
    exact leg_zero fun e ↦ hu (mem_cube.mp e t (fun b ↦ ht (Parallel.incidence.mpr b)))
  have hl (i) (hi : i ∈ I) : p i ⊆ B ∧ residual d A B L i = leg d (p i) := by
    have hs : p i ⊆ B :=
      fun s hs ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hI hi)).2.pairs s hs⟩
    exact ⟨hs,residual_leg h hs rfl⟩
  have h₁ := reduce_net h (p := p) (R := L) (w := awards hk z p) (fun _ ↦ award_nn hk z _)
    (fun _ ↦ award_budget (Fin.pos d) hk hg hz _) (fun _ _ ↦ sqrt_nonneg _) hp
  have h₂ := pair_net (z := z) (B := B) (R := residual d A B L) hk (pair_reference hm hg)
    (fun _ hs ↦ (mem_filter.mp hs).2)
    hd hb I hI hi (fun _ _ ↦ residual_nn _ _) (residual_support h hp) hl
  have hx := h₁.trans (mul_le_mul_of_nonneg_left h₂ (billOn_nn p A))
  simp only [residual_size h,he] at hx
  have hu : billOn p univ = billOn p A * billOn p B := by
    unfold billOn
    rw [← prod_union h,he]
  simp only [net,cube_univ,rowSize,L,leg,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hx
  rw [← (Equiv.piComm (fun (_ : Fin m) (_ : Symbol m) ↦ Fin m)).symm.sum_comp,hu]
  apply hx.trans_eq
  rw [mul_left_comm,mul_assoc (billOn p A)]
  rfl

end
end
end Sudoku.Rect.Stack.Masks
