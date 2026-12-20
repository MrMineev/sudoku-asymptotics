module

public import Sudoku.MinorAverage
public import Sudoku.MinorMass
public import Sudoku.BestMinor

/-! # Summing the penalized submatrices over the original frequency mesh -/

namespace Sudoku.Pinning
@[expose] public section
open Real Mesh Filter Finset
open scoped Classical
noncomputable section
variable {m k q : ℕ} {η : ℝ} {ζ : ℂ}

abbrev Choice (k m : ℕ) := (Fin k ↪ Fin m) × (Fin k ↪ Fin m)

def penalty (η : ℝ) (m k : ℕ) := exp (-(η * ((m-k:ℕ):ℝ) * (m:ℝ)^2))

def pool (η : ℝ) (z : Cell m → ℂ) :=
  ∑ k ∈ range (m+1), penalty η m k *
    ∑ p : Choice k m, lifted (block z p.1 p.2) ^ (k^2)

private theorem single_le_nested {ι : ℕ → Type} [∀ j, Fintype (ι j)]
    (a : ℕ → ℝ) (f : ∀ j, ι j → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hf : ∀ j p, 0 ≤ f j p) (hk : k ≤ m) (p : ι k) :
    a k * f k p ≤ ∑ j ∈ range (m+1), a j * ∑ i, f j i :=
  (mul_le_mul_of_nonneg_left (single_le_sum (f := f k) (fun i _ ↦ hf k i)
    (mem_univ p)) (ha k)).trans
    (single_le_sum (f := fun j ↦ a j * ∑ i, f j i)
      (fun j _ ↦ mul_nonneg (ha j) (sum_nonneg fun i _ ↦ hf j i))
      (mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem single_le_pool (η : ℝ) (z : Cell m → ℂ) (u v : Fin k ↪ Fin m) (hk : k ≤ m) :
    penalty η m k * lifted (block z u v) ^ (k^2) ≤ pool η z := by
  exact single_le_nested (ι := fun j ↦ Choice j m) (penalty η m)
    (fun j p ↦ lifted (block z p.1 p.2) ^ (j^2)) (fun _ ↦ (exp_pos _).le)
    (fun _ _ ↦ pow_nonneg (lifted_nn _) _) hk (u,v)

private theorem mesh_sum {ι : Type} (s : Finset ι) (f : ι → (Cell m → ℂ) → ℝ) :
    average ζ q (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, average ζ q (f i) := by
  simp only [average,← sum_div]
  rw [sum_comm]

private theorem mesh_factor (a : ℝ) (f : (Cell m → ℂ) → ℝ) :
    average ζ q (fun z ↦ a * f z) = a * average ζ q f := by
  rw [average,average,← mul_sum,mul_div_assoc]

theorem pool_formula [NeZero q] (η : ℝ) (ζ : ℂ) (m : ℕ) :
    average ζ q (pool (m := m) η) = ∑ k ∈ range (m+1), penalty η m k *
      ((Fintype.card (Choice k m):ℝ) *
        average ζ q (fun z : Cell k → ℂ ↦ lifted z ^ (k^2))) := by
  unfold pool
  rw [mesh_sum]
  apply sum_congr rfl
  intro j _
  rw [mesh_factor,mesh_sum]
  congr 1
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_congr rfl
  intro p _
  exact average_restrict ζ (Prod.map p.1 p.2)
    (p.1.injective.prodMap p.2.injective) (fun w ↦ lifted w ^ (j^2))

private theorem count_choices (hm : 0 < m) (hk : k ≤ m) :
    (Fintype.card (Choice k m):ℝ) ≤ exp (2 * log m * m) := by
  rw [show 2 * log m * m = (m:ℝ) * (log m + log m) by ring,
    exp_nat_mul,exp_add,exp_log (by positivity),mul_pow]
  have hc : Fintype.card (Fin k ↪ Fin m) ≤ m^m := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_right hm hk)
  rw [Fintype.card_prod]
  exact_mod_cast Nat.mul_le_mul hc hc

theorem pool_budget_at (hm' : 0 < m) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ k ≤ m, Mesh.mass k ^ (k^2) ≤
      Mesh.mass m ^ (m^2) * exp (η * ((m-k:ℕ):ℝ) * (m:ℝ)^2)) :
    (∑ k ∈ range (m+1), penalty η m k * ((Fintype.card (Choice k m):ℝ) *
      (Mesh.mass k ^ (k^2) * exp (allowance B (m^4) k)))) ≤
      Mesh.mass m ^ (m^2) * exp ((1+B+10*log m)*m) := by
  have hp := Mesh.mass_pos hm'
  have hn : 0 ≤ log m := log_nonneg (by exact_mod_cast hm')
  have he (k : ℕ) (hk : k ∈ range (m+1)) :
      penalty η m k * ((Fintype.card (Choice k m):ℝ) *
        (Mesh.mass k ^ (k^2) * exp (allowance B (m^4) k))) ≤
        Mesh.mass m ^ (m^2) * exp ((B + 10 * log m) * m) := by
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    have ha : 0 ≤ Mesh.mass k := by unfold Mesh.mass; positivity
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (count_choices hm' hk')
      (mul_le_mul_of_nonneg_right (hs k hk') (exp_pos _).le) (by positivity)
      (exp_pos _).le) (exp_pos _).le).trans
    unfold allowance
    rw [Nat.cast_pow,log_pow]
    push_cast
    generalize η * ((m-k:ℕ):ℝ) * (m:ℝ)^2 = x
    rw [exp_neg]
    field_simp
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ m by exact_mod_cast hk')
      (show 0 ≤ B + 8 * log m by positivity)]
  apply (sum_le_sum he).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)).trans
  rw [mul_left_comm,← exp_add]
  exact le_of_eq (by congr 2; ring)

theorem pool_budget (hη : 0 < η) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ m : ℕ in atTop,
      (∑ k ∈ range (m+1), penalty η m k * ((Fintype.card (Choice k m):ℝ) *
        (Mesh.mass k ^ (k^2) * exp (allowance B (m^4) k)))) ≤
        Mesh.mass m ^ (m^2) * exp (η * (m:ℝ)^2) := by
  filter_upwards [minor_mass_small hη,eventually_ge_atTop 1,
    log_small (show 0 < η/20 by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(1+B)/η))]
    with m hs hm hl hb
  have hp := Mesh.mass_pos hm
  apply (pool_budget_at hm hB hs).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  rw [div_le_iff₀ hη] at hb
  linarith [mul_le_mul_of_nonneg_right (show 1 + B + 10*log m ≤ η * m by linarith)
    (Nat.cast_nonneg (α := ℝ) m)]

theorem pool_mesh (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ ζ : ℂ, IsPrimitiveRoot ζ (m^4) →
      average ζ (m^4) (pool (m := m) η) ≤
        Mesh.mass m ^ (m^2) * exp (η * (m:ℝ)^2) := by
  obtain ⟨B,hB,ht⟩ := lifted_mesh
  filter_upwards [pool_budget hη hB,eventually_ge_atTop 4] with m hs hm ζ hz
  have hq : 16*m^2 ≤ m^4 := by
    rw [show m^4 = m^2 * m^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  let _ : NeZero (m^4) := ⟨by positivity⟩
  rw [pool_formula]
  apply le_trans _ hs
  apply sum_le_sum
  intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have hq' : 16*k^2 ≤ m^4 := le_trans (by gcongr) hq
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ht k _ hq' ζ hz (by positivity)) (Nat.cast_nonneg _)) (exp_pos _).le

end
end
end Sudoku.Pinning
