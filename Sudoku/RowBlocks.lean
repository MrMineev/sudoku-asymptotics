module

public import Sudoku.PrivateLink

/-! # Splitting the symbol cube into a row support and its complement -/

namespace Sudoku.Network.Disc
@[expose] public section
open Finset Letters Real
open SymbolAction (Positions)
open scoped Classical
noncomputable section

section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {A B : Finset α}

def mix (A : Finset α) (u v : α → β) := fun t ↦ if t ∈ A then u t else v t

theorem split_cube (h : Disjoint A B) (b : β) (f : (α → β) → ℝ) :
    ∑ w ∈ cube b (A ∪ B), f w =
      ∑ v ∈ cube b B, ∑ u ∈ cube b A, f (mix A u v) := by
  rw [← sum_product' (cube b B) (cube b A) (fun v u ↦ f (mix A u v))]
  symm
  let c : α → β := fun _ ↦ b
  refine sum_bij' (fun x _ ↦ mix A x.2 x.1) (fun w _ ↦ (mix B w c,mix A w c))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    apply mem_cube.mpr
    intro t ht
    simp only [mem_union,not_or] at ht
    simp [mix,ht.1,mem_cube.mp (mem_product.mp hx).1 t ht.2]
  · intro w _
    exact mem_product.mpr ⟨mem_cube.mpr fun t ht ↦ by simp [mix,ht,c],
      mem_cube.mpr fun t ht ↦ by simp [mix,ht,c]⟩
  · intro x hx
    apply Prod.ext <;> funext t
    · by_cases ht : t ∈ B
      · simp [mix,ht,disjoint_right.mp h ht]
      simp [mix,ht,c,mem_cube.mp (mem_product.mp hx).1 t ht]
    by_cases ht : t ∈ A
    · simp [mix,ht]
    simp [mix,ht,c,mem_cube.mp (mem_product.mp hx).2 t ht]
  intro w hw
  funext t
  by_cases ha : t ∈ A
  · simp [mix,ha]
  by_cases hb : t ∈ B
  · simp [mix,ha,hb]
  simp [mix,ha,hb,c,mem_cube.mp hw t (by simp [ha,hb])]

end

variable {m : ℕ} {A B : Positions m} {d : Fin m} {R : Sheet m}
  {p : Mask m} {i : Fin m} {z : Cell m → ℂ}

def part (d : Fin m) (A : Positions m) (r : Row (Symbol m) m) (v u : Word m) :=
  if u ∈ cube d A then r (mix A u v) else 0

def pieceRows (d : Fin m) (A : Positions m) (R : Sheet m) (v : Plane m) : Sheet m :=
  fun k ↦ part d A (R k) (fun t ↦ v t k)

def residual (d : Fin m) (A B : Positions m) (R : Sheet m) : Sheet m :=
  fun k v ↦ if v ∈ cube d B then rowSize d A (part d A (R k) v) else 0

theorem residual_nn (k : Fin m) (v : Word m) : 0 ≤ residual d A B R k v := by
  unfold residual
  split
  · exact sqrt_nonneg _
  exact le_rfl

theorem residual_size (h : Disjoint A B) (k : Fin m) :
    rowSize d B (residual d A B R k) = rowSize d (A ∪ B) (R k) := by
  rw [rowSize,rowSize,split_cube h]
  congr 1
  apply sum_congr rfl
  intro v hv
  rw [residual,ite_eq_left hv,rowSize,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact sum_congr rfl fun u hu ↦ by rw [part,ite_eq_left hu]

theorem residual_support (h : Disjoint A B) (hp : Supported d (active p) (A ∪ B) R) :
    Supported d (active p) B (residual d A B R) := by
  intro t ht k hk v hv
  have hz (u) : part d A (R k) v u = 0 := by
    unfold part
    rw [hp t (mem_union_right _ ht) k hk _ (by simpa [mix,disjoint_right.mp h ht] using hv)]
    simp
  simp [residual,rowSize,hz]

theorem piece_support (hp : Supported d (active p) (A ∪ B) R) (v : Plane m) :
    Supported d (active p) A (pieceRows d A R v) := by
  intro t ht k hk u hu
  unfold pieceRows part
  rw [hp t (mem_union_left _ ht) k hk _ (by simpa [mix,ht] using hu)]
  simp

theorem leg_zero {u : Word m} (hu : u ∉ cube d A) : leg d A u = 0 := by
  have he : inputs d A u = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    apply hu
    rw [← (mem_filter.mp hx).2]
    exact mem_cube.mpr fun t ht ↦ by simp [trim,ht]
  simp [leg,grouped,he]

theorem residual_leg (h : Disjoint A B) (hi : p i ⊆ B) (hl : R i = leg d (p i)) :
    residual d A B R i = leg d (p i) := by
  funext v
  unfold residual
  rw [hl]
  split
  · rename_i hv
    have hn : (fun _ ↦ d) ∈ cube d A := mem_cube.mpr fun _ _ ↦ rfl
    have he : mix A (fun _ ↦ d) v = v := by
      funext t
      by_cases ht : t ∈ A
      · simp [mix,ht,mem_cube.mp hv t (disjoint_left.mp h ht)]
      simp [mix,ht]
    rw [rowSize,sum_eq_single_of_mem _ hn,part,ite_eq_left hn,he,
      sqrt_sq (show 0 ≤ leg d (p i) v from sqrt_nonneg _)]
    intro u hu hne
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
    have ha : t ∈ A := by_contra fun e ↦ ht (mem_cube.mp hu t e)
    have hx : mix A u v ∉ cube d (p i) := fun e ↦ ht (by
      simpa [mix,ha] using mem_cube.mp e t (fun hh ↦ disjoint_left.mp h ha (hi hh)))
    rw [part,ite_eq_left hu,leg_zero hx,zero_pow (by decide : 2 ≠ 0)]
  rename_i hv
  exact (leg_zero (fun e ↦ hv (mem_cube.mpr fun t ht ↦ mem_cube.mp e t
    (fun hh ↦ ht (hi hh))))).symm

theorem piece_leg (v : Word m) :
    part d A (leg d A) v = leg d A ∨ part d A (leg d A) v = 0 := by
  by_cases hv : ∀ t ∉ A, v t = d
  · left
    funext u
    unfold part
    split
    · rename_i hu
      have he : mix A u v = u := by
        funext t
        by_cases ht : t ∈ A
        · simp [mix,ht]
        simp [mix,ht,hv t ht,mem_cube.mp hu t ht]
      rw [he]
    exact (leg_zero ‹_›).symm
  right
  push Not at hv
  obtain ⟨t,ht,hn⟩ := hv
  funext u
  have he : mix A u v ∉ cube d A := fun e ↦ hn (by simpa [mix,ht] using mem_cube.mp e t ht)
  simp [part,leg_zero he]

theorem network_split (h : Disjoint A B) :
    network z p d (A ∪ B) R =
      ∑ v ∈ cube (fun _ ↦ d) B, score (active p) (tickets z p) B v *
        network z p d A (pieceRows d A R v) := by
  rw [network,split_cube h]
  apply sum_congr rfl
  intro v _
  rw [network,mul_sum]
  apply sum_congr rfl
  intro u hu
  have he : rowsValue R (mix A u v) = rowsValue (pieceRows d A R v) u := by
    apply prod_congr rfl
    intro k _
    have hk : (fun t ↦ u t k) ∈ cube d A :=
      mem_cube.mpr fun t ht ↦ congrFun (mem_cube.mp hu t ht) k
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

end
end
end Sudoku.Network.Disc
