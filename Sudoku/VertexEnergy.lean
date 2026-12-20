module

public import Sudoku.GraphSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Squared vertex weights with a restricted set of neighbours -/

namespace Sudoku
@[expose] public section
open Finset
open scoped Classical
noncomputable section
variable {m b d : ℕ}

def energy (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ range (m+1), (m.choose d : ℝ) * w d ^ 2

private theorem choose_dilate (hb : b ≤ m) (hd : 2 ≤ d) :
    m^2 * b.choose d ≤ b^2 * m.choose d := by
  rcases b with _ | b
  · simp [Nat.choose_eq_zero_of_lt (show 0 < d by omega)]
  rcases m with _ | m
  · omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 2 d]
  apply le_of_mul_le_mul_right _ (show 0 < (d+1+1)*(d+1) by positivity)
  have h (n : ℕ) : (n+1).choose (d+1+1) * ((d+1+1)*(d+1)) =
      (n+1) * (n * (n-1).choose d) := by
    rw [← mul_assoc,← Nat.add_one_mul_choose_eq,mul_assoc]
    cases n with
    | zero => simp
    | succ n => rw [← Nat.add_one_mul_choose_eq,Nat.add_sub_cancel]
  rw [mul_assoc, mul_assoc ((b+1)^2), h, h]
  have hbm : (m+1)*b ≤ (b+1)*m := by nlinarith
  have hc := Nat.choose_le_choose d (show b-1 ≤ m-1 by omega)
  calc
    _ = (m+1)*(b+1)*(((m+1)*b) * (b-1).choose d) := by ring
    _ ≤ (m+1)*(b+1)*(((b+1)*m) * (m-1).choose d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hbm hc)
    _ = _ := by ring

theorem energy_le {w : ℕ → ℝ} (hw : ∀ d < 2, w d = 0)
    (hm : 0 < m) (hb : b ≤ m) :
    energy w b ≤ ((b:ℝ)/m)^2 * energy w m := by
  unfold energy
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ hb)) (by intros; positivity))
  apply sum_le_sum
  intro i _
  by_cases hi : i < 2
  · simp [hw i hi]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast choose_dilate hb (le_of_not_gt hi)

abbrev Endpoint (m : ℕ) := Cell m → Fin m

def neighbours (v u : Endpoint m) (E : Finset (Cell m)) (i : Fin m) :=
  (E.filter fun e ↦ v e = i).image u

def vertexProduct (w : ℕ → ℝ) (v u : Endpoint m) (E : Finset (Cell m)) :=
  ∏ i ∈ E.image v, w (neighbours v u E i).card

/-- Forget the degree constraints on the other side. The remaining choices
are independent subsets of `B`, one for each vertex in `A`. -/
theorem sum_vertex_sq (w : ℕ → ℝ) {v u : Endpoint m}
    (hinj : Function.Injective (fun e ↦ (v e,u e)))
    {A B : Finset (Fin m)} {S : Finset (Finset (Cell m))}
    (hs : ∀ E ∈ S, E.image v = A ∧ E.image u = B) :
    ∑ E ∈ S, vertexProduct w v u E ^ 2 ≤ energy w B.card ^ A.card := by
  let F (E : Finset (Cell m)) (i : A) := neighbours v u E i
  have sub {E G : Finset (Cell m)} (he : E ∈ S) (h : F E = F G) : E ⊆ G := by
    intro e he'
    let i : A := ⟨v e, (hs E he).1 ▸ mem_image_of_mem v he'⟩
    have hu : u e ∈ F G i := by
      rw [← h]
      exact mem_image_of_mem u (mem_filter.mpr ⟨he',rfl⟩)
    obtain ⟨g,hg,hu⟩ := mem_image.mp hu
    obtain ⟨hg,hv⟩ := mem_filter.mp hg
    exact hinj (show (v g,u g) = (v e,u e) from Prod.ext hv hu) ▸ hg
  have hf : Set.InjOn F ↑S :=
    fun _ he _ hg h ↦ Subset.antisymm (sub he h) (sub hg h.symm)
  let T := Fintype.piFinset (fun _ : A ↦ B.powerset)
  have ht : S.image F ⊆ T := by
    intro f h
    obtain ⟨E,he,rfl⟩ := mem_image.mp h
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_powerset.mpr
    rw [← (hs E he).2]
    exact image_mono u (filter_subset _ _)
  calc
    _ = ∑ f ∈ S.image F, ∏ i : A, w (f i).card ^ 2 := by
      rw [sum_image hf]
      apply sum_congr rfl
      intro E he
      rw [vertexProduct,(hs E he).1,prod_subtype A (fun _ ↦ Iff.rfl),prod_pow]
    _ ≤ ∑ f ∈ T, ∏ i : A, w (f i).card ^ 2 :=
      sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ prod_nonneg fun _ _ ↦ sq_nonneg _)
    _ = ∏ _i : A, ∑ s ∈ B.powerset, w s.card ^ 2 :=
      (prod_univ_sum (fun _ : A ↦ B.powerset) (fun _ s ↦ w s.card ^ 2)).symm
    _ = _ := by
      simp only [prod_const,card_univ,Fintype.card_coe,
        sum_powerset_apply_card (fun d ↦ w d ^ 2),nsmul_eq_mul,energy]

end
end
end Sudoku
