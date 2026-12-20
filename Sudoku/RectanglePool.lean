module

public import Sudoku.CompressedLift
public import Sudoku.RectanglePinFrequency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sum all minor sizes on the partial-stack mesh -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Real Filter Pinning
open scoped Classical
noncomputable section
variable {m k n : ℕ} {η : ℝ}

def projection (e : Fin k ↪ Fin m) (a : Cell m) : Index m k := (slot e a.1,a.2)

theorem projection_rank (e : Fin k ↪ Fin m) : k*m ≤ Mesh.rank (projection e) := by
  let g : Fin k × Fin m → Index m k := Prod.map some id
  have hi : Function.Injective g := Option.some_injective _ |>.prodMap Function.injective_id
  have hs : univ.image g ⊆ univ.image (projection e) := by
    intro a ha
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨(e i,j),mem_univ _,Prod.ext ((slot_some _ _ _).mpr rfl) rfl⟩
  apply le_trans _ (card_le_card hs)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem projection_mass (hm : 0 < m) (hn : n ≤ m) (e : Fin k ↪ Fin m)
    (p : Pinning.Choice n m) :
    Mesh.mass n ^ Mesh.rank (projection e ∘ Prod.map p.1 p.2) *
      Mesh.mass m ^ (m^2-k*m) ≤ Mesh.mass n ^ (n^2) := by
  let r := Mesh.rank (projection e ∘ Prod.map p.1 p.2)
  have hr : n^2-r ≤ m^2-k*m :=
    (Mesh.rank_loss (projection e) _ (p.1.injective.prodMap p.2.injective)).trans
      (Nat.sub_le_sub_left (projection_rank e) _)
  have ha : 0 ≤ Mesh.mass n := by unfold Mesh.mass; positivity
  have hb := Mesh.mass_pos hm
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hb.le (mass_unit m) hr).trans
    (pow_le_pow_left₀ hb.le (mass_antitone hn) _)) (pow_nonneg ha _)).trans_eq
  rw [← pow_add,Nat.add_sub_of_le (Mesh.rank_le _)]

theorem projection_pool_at {B Y : ℝ} (hm : 4 ≤ m)
    (ht : ∀ n q : ℕ, 16*n^2 ≤ q → ∀ ζ : ℂ, IsPrimitiveRoot ζ q → 0 < q →
      ∀ (J : Type) [Fintype J] [DecidableEq J] (p : Cell n → J),
      (∑ w : J → Fin q, lifted (Sudoku.phase ζ (w ∘ p)) ^ (n^2)) / (q:ℝ)^Fintype.card J ≤
        Mesh.mass n ^ Mesh.rank p * exp (Mesh.allowance B q n))
    (hs : (∑ n ∈ range (m+1), Pinning.penalty η m n *
      ((Fintype.card (Pinning.Choice n m):ℝ) *
        (Mesh.mass n ^ (n^2) * exp (Mesh.allowance B (m^4) n)))) ≤
      Mesh.mass m ^ (m^2) * exp Y) :
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) → ∀ k (e : Fin k ↪ Fin m),
      (∑ w : Index m k → Fin (m^4), pool η (unfoldRows e (phase ζ w))) /
        ((m^4:ℕ):ℝ)^Fintype.card (Index m k) ≤
          Mesh.mass m ^ (k*m) * exp Y := by
  intro ζ hz k e
  have hk : k ≤ m := by simpa using Fintype.card_le_of_embedding e
  have hm' : 0 < m := by omega
  have hp := Mesh.mass_pos hm'
  have hq : 16*m^2 ≤ m^4 := by
    rw [show m^4 = m^2 * m^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  apply le_of_mul_le_mul_right _ (pow_pos hp (m^2-k*m))
  rw [mul_right_comm _ (exp _),← pow_add,Nat.add_sub_of_le
    (show k*m ≤ m^2 by rw [sq]; gcongr)]
  apply le_trans _ hs
  unfold pool
  rw [sum_comm,sum_div,sum_mul]
  apply sum_le_sum
  intro n hn
  have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [← mul_sum,mul_div_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [sum_comm,sum_div,sum_mul,← nsmul_eq_mul,← card_univ (α := Pinning.Choice n m),← sum_const]
  apply sum_le_sum
  intro p _
  have hq' : 16*n^2 ≤ m^4 := le_trans (by gcongr) hq
  have hb := ht n _ hq' ζ hz (by positivity) (Index m k) (projection e ∘ Prod.map p.1 p.2)
  apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (projection_mass hm' hn' e p) (exp_pos _).le

theorem projection_pool (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) → ∀ k (e : Fin k ↪ Fin m),
      (∑ w : Index m k → Fin (m^4), pool η (unfoldRows e (phase ζ w))) /
        ((m^4:ℕ):ℝ)^Fintype.card (Index m k) ≤
          Mesh.mass m ^ (k*m) * exp (η * (m:ℝ)^2) := by
  obtain ⟨B,hB,ht⟩ := compressed_lifted
  filter_upwards [pool_budget hη hB,eventually_ge_atTop 4] with m hs hm
  exact projection_pool_at hm ht hs

end
end
end Sudoku.Rect.Stack
