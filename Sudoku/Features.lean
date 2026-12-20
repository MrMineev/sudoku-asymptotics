module

public import Sudoku.GraphEnergy
public import Sudoku.Stars

/-! # Factoring the centred orthogonality kernel at the ends of each edge -/

namespace Sudoku.Network
@[expose] public section
open Finset Function
open scoped BigOperators Classical
noncomputable section
variable {m : ℕ} {I J : Type} [Fintype J]

theorem prod_mean [DecidableEq I] [Fintype I] (f : I → J → ℝ) :
    (∏ i, 𝔼 j, f i j) = 𝔼 x : I → J, ∏ i, f i (x i) := by
  simp only [expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,NNRat.cast_pow,
    inv_pow,Fintype.prod_sum]

variable [Nonempty J]

theorem prod_mean_on [DecidableEq I] [Fintype I] (S : Finset I) (f : I → J → ℝ) :
    (∏ i ∈ S, 𝔼 j, f i j) = 𝔼 x : I → J, ∏ i ∈ S, f i (x i) := by
  have h (i : I) : (𝔼 j, if i ∈ S then f i j else 1) =
      if i ∈ S then 𝔼 j, f i j else 1 := by by_cases hi : i ∈ S <;> simp [hi]
  simpa only [h,prod_ite_mem,univ_inter] using
    prod_mean (fun i j ↦ if i ∈ S then f i j else 1)

abbrev Feature (m : ℕ) (J : Type) := X m → J → ℝ

def Factors (L R : Feature m J) : Prop :=
  ∀ x y, centred x y = 𝔼 j, L x j * R y j

def moment (L : Feature m J) (S : Finset (Fin m)) : Tensor (Fin m) J :=
  fun x ↦ 𝔼 z : Skeleton m, ∏ k ∈ S, L (z.val k) (x k)

abbrev Orientation (m : ℕ) := Cell m ≃ Cell m
abbrev src (o : Orientation m) (e : Cell m) := (o e).1
abbrev dst (o : Orientation m) (e : Cell m) := (o e).2

def line (o : Orientation m) (i : Fin m) (x : Cell m → J) (k : Fin m) :=
  x (o.symm (i,k))

def vertex (o : Orientation m) (L : Feature m J) (E : Finset (Cell m)) (i : Fin m) :
    Tensor (Cell m) J :=
  fun x ↦ moment L (neighbours (src o) (dst o) E i) (line o i x)

omit [Fintype J] [Nonempty J] in
theorem side_mean [NeZero m] (o : Orientation m) (L : Feature m J)
    (E : Finset (Cell m)) (x : Cell m → J) :
    (𝔼 s : Side m, ∏ e ∈ E, L ((s (src o e)).val (dst o e)) (x e)) =
      ∏ i ∈ E.image (src o), vertex o L E i x := by
  let _ : Nonempty (Skeleton m) := Fintype.card_pos_iff.mp (skeleton_pos m)
  let F (i : Fin m) (z : Skeleton m) :=
    ∏ e ∈ E with src o e = i, L (z.val (dst o e)) (x e)
  calc
    _ = 𝔼 s : Side m, ∏ i ∈ E.image (src o), F i (s i) := by
      apply expect_congr rfl
      intro s _
      rw [← prod_fiberwise_of_maps_to (s := E) (g := src o) (t := E.image (src o))
        (fun _ h ↦ mem_image_of_mem _ h)]
      apply prod_congr rfl
      intro i _
      exact prod_congr rfl fun e h ↦ by rw [(mem_filter.mp h).2]
    _ = _ := by
      rw [← prod_mean_on _ F]
      apply prod_congr rfl
      intro i _
      apply expect_congr rfl
      intro z _
      unfold neighbours
      rw [prod_image]
      · apply prod_congr rfl
        intro e h
        rw [line,← (mem_filter.mp h).2]
        exact congrArg (L _) (congrArg x (o.symm_apply_apply e).symm)
      · intro e he k hk h
        exact o.injective (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hk).2.symm) h)

abbrev row (m : ℕ) : Orientation m := Equiv.refl _
abbrev col (m : ℕ) : Orientation m := Equiv.prodComm _ _

theorem diagram_network [NeZero m] {L R : Feature m J} (h : Factors L R)
    (E : Finset (Cell m)) :
    diagram E = 𝔼 x, (∏ i ∈ E.image Prod.fst, vertex (row m) L E i x) *
      ∏ i ∈ E.image Prod.snd, vertex (col m) R E i x := by
  have he (p : Pairing m) : ∏ e ∈ E, edge p e =
      𝔼 x : Cell m → J, ∏ e ∈ E, L (leftWord p e) (x e) * R (rightWord p e) (x e) := by
    simp only [edge,h _ _]
    exact prod_mean_on E (fun e j ↦ L (leftWord p e) j * R (rightWord p e) j)
  have hd : diagram E = 𝔼 p : Pairing m, ∏ e ∈ E, edge p e := by
    rw [diagram,expect_univ,NNRat.smul_def,NNRat.cast_inv,NNRat.cast_natCast,div_eq_inv_mul]
  rw [hd]
  simp_rw [he,prod_mul_distrib]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [← univ_product_univ,expect_product]
  exact (Fintype.expect_mul_expect
    (fun s : Side m ↦ ∏ e ∈ E, L ((s e.1).val e.2) (x e))
    (fun t : Side m ↦ ∏ e ∈ E, R ((t e.2).val e.1) (x e))).symm.trans
    (congrArg₂ (· * ·) (side_mean (row m) L E x) (side_mean (col m) R E x))

end
end
end Sudoku.Network
