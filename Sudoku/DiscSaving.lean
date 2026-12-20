module

public import Sudoku.RowBlocks

/-! # Multiplying the savings on independent row supports -/

namespace Sudoku.Network.Disc
@[expose] public section
open Finset Letters Real Filter
open SymbolAction (Positions)
open scoped Classical
noncomputable section
variable {m T : ℕ} {δ : ℝ} {d : Fin m} {p : Mask m} {z : Cell m → ℂ}
  {i : Fin m} {R : Sheet m} {B : Positions m}

theorem Good.block (hz : Good z) (hd : 0 ≤ δ) (hb : 16 * (T:ℝ) ≤ m * δ^2)
    (hi : Eligible T p i) (h : Disjoint (p i) B)
    (hr : ∀ k u, 0 ≤ R k u) (hp : Supported d (active p) (p i ∪ B) R)
    (hl : R i = leg d (p i)) :
    network z p d (p i ∪ B) R ≤
      δ * pay p (p i) * network z p d B (residual d (p i) B R) := by
  rw [network_split h]
  conv_rhs => rw [network,mul_sum]
  apply sum_le_sum
  intro v hv
  have he : rowsValue (residual d (p i) B R) v =
      ∏ k, rowSize d (p i) (pieceRows d (p i) R v k) := by
    exact prod_congr rfl fun k _ ↦ ite_eq_left (mem_cube.mpr fun t ht ↦
      congrFun (mem_cube.mp hv t ht) k)
  rw [he,mul_left_comm (δ * _)]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ ↦ solo_nonneg (prize_nn _ _) _ _)
  let L := pieceRows d (p i) R v
  have hn (k u) : 0 ≤ L k u := by
    unfold L pieceRows part
    split
    · exact hr _ _
    exact le_rfl
  have hL : L i = leg d (p i) ∨ L i = 0 := by
    unfold L pieceRows
    rw [hl]
    exact piece_leg _
  change network z p d (p i) L ≤ δ * pay p (p i) * ∏ k, rowSize d (p i) (L k)
  rcases hL with hL | hL
  · obtain ⟨s,hs,j,hij,ha,hj⟩ := hi.link
    let S := (p i).erase s
    have he' : p i = insert s S := (insert_erase hs).symm
    have hs' : 16 * (S.card:ℝ) ≤ m * δ^2 :=
      le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        ((card_le_card (erase_subset s (p i))).trans hi.small)) (by norm_num)) hb
    have hu : Supported d (active p) (p i) L := piece_support hp v
    rw [he'] at hu hL ⊢
    exact hz.private_link hd (notMem_erase _ _) hs' hij ha hj he' hL hn hu
  have hx (w : Plane m) : rowsValue L w = 0 :=
    prod_eq_zero (mem_univ i) (by rw [hL]; rfl)
  simp only [network,hx,mul_zero,sum_const_zero]
  exact mul_nonneg (mul_nonneg hd (pay_nn ..)) (prod_nonneg fun _ _ ↦ sqrt_nonneg _)

theorem Good.blocks (hz : Good z) (hd : 0 ≤ δ) (hb : 16 * (T:ℝ) ≤ m * δ^2)
    (I : Finset (Fin m)) (hI : I ⊆ candidates T p) (hi : Independent p I)
    (hr : ∀ k u, 0 ≤ R k u) (hp : Supported d (active p) B R)
    (hl : ∀ i ∈ I, p i ⊆ B ∧ R i = leg d (p i)) :
    network z p d B R ≤ δ ^ I.card * (pay p B * ∏ k, rowSize d B (R k)) := by
  induction I using Finset.induction_on generalizing B R with
  | empty =>
    rw [card_empty,pow_zero,one_mul]
    exact tensor_cube (B := fun t ↦ reserve m (active p t).card)
      (fun _ ↦ prize_nn _ _) hr hp (fun _ ↦ hz.squares _)
  | @insert i I hn ih =>
    obtain ⟨hs,he⟩ := hl i (mem_insert_self ..)
    let C := B \ p i
    have hc : Disjoint (p i) C := disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp hb).2 ha
    have hu : p i ∪ C = B := union_sdiff_of_subset hs
    have hp' : Supported d (active p) (p i ∪ C) R := by rw [hu]; exact hp
    have h1 := hz.block hd hb (mem_filter.mp (hI (mem_insert_self ..))).2 hc hr hp' he
    rw [hu] at h1
    apply h1.trans
    have h2 := ih (B := C) (R := residual d (p i) C R)
      (fun _ hk ↦ hI (mem_insert_of_mem hk))
      (fun _ hk _ hj ↦ hi _ (mem_insert_of_mem hk) _ (mem_insert_of_mem hj))
      (fun _ _ ↦ residual_nn _ _) (residual_support hc hp') (by
        intro k hk
        obtain ⟨hk',hl'⟩ := hl k (mem_insert_of_mem hk)
        have hh := hi k (mem_insert_of_mem hk) i (mem_insert_self ..) (fun e ↦ hn (e ▸ hk))
        have ht : p k ⊆ C := fun t ht ↦ mem_sdiff.mpr ⟨hk' ht,disjoint_left.mp hh ht⟩
        exact ⟨ht,residual_leg hc ht hl'⟩)
    simp_rw [residual_size hc,hu] at h2
    apply (mul_le_mul_of_nonneg_left h2 (mul_nonneg hd (pay_nn ..))).trans_eq
    have hx : pay p B = pay p (p i) * pay p C := by
      unfold pay
      rw [← prod_union hc,hu]
    rw [card_insert_of_notMem hn,pow_succ δ,hx]
    ring

theorem Good.saving (hz : Good z) (hd : 0 ≤ δ) (hb : 16 * (T:ℝ) ≤ m * δ^2) :
    Saving T δ z := by
  intro d p I hI hi
  let L : Sheet m := fun k ↦ leg d (p k)
  have hp : Supported d (active p) univ L := by
    intro t _ k hk u hu
    exact leg_zero fun h ↦ hu (mem_cube.mp h t (fun e ↦ hk (Parallel.incidence.mpr e)))
  have h := hz.blocks hd hb I hI hi (fun _ _ ↦ sqrt_nonneg _) hp
    (fun k _ ↦ ⟨subset_univ _,rfl⟩)
  simp only [network,cube_univ,rowSize,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
  rw [remainingSum,← (Equiv.piComm (fun (_ : Fin m) (_ : Symbol m) ↦ Fin m)).symm.sum_comp]
  exact h

theorem bound : Masking.DiscBound := by
  apply disc_of_saving
  have ht : Tendsto (fun m : ℕ ↦ (m:ℝ) * discount^2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (pow_pos discount_pos _)
  filter_upwards [ht.eventually (eventually_ge_atTop (16 * (limit:ℝ)))] with m hm z hz
  exact hz.saving discount_pos.le hm

end
end
end Sudoku.Network.Disc
