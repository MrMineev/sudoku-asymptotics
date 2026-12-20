module

public import Sudoku.RectangleModel

/-! # Fixed-size sums for the partial-stack correction, including one or two ordinary rows -/

namespace Sudoku.Rect
@[expose] public section
open Mesh Finset Filter Topology
open scoped Classical
noncomputable section
variable {m k h b l n : ℕ}

theorem sameRows.extend {p : Fin b → Option (Fin l)} {q : Fin b → Option (Fin k)}
    (h : sameRows p q) (hl : l ≤ k) :
    ∃ r : Option (Fin l) ↪ Option (Fin k), r none = none ∧ r ∘ p = q := by
  obtain ⟨f,hf⟩ := ((same_pin p q 0 0).mpr h).extend (Nat.succ_le_succ hl)
  let r := (finSuccEquiv' (0 : Fin (l+1))).symm.toEmbedding.trans
    (f.trans (finSuccEquiv' (0 : Fin (k+1))).toEmbedding)
  refine ⟨r,?_,?_⟩
  · have he := congrFun hf 0
    simp [pin] at he
    simp [r,he]
  · funext i
    have he := congrFun hf i.succ
    simp [pin] at he
    simp [r,he]

theorem model_agrees (hm : 3 ≤ m) {p : Fin b → Index 3 3} {q : Fin b → Index m k}
    (ha : agrees p q) (h : ℕ) (z : Fin n → Fin b) :
    modelTerm m k h (q ∘ z) = modelTerm m k h (p ∘ z) := by
  let u := (Fin.castLEEmb (show k ≤ k+3 by omega)).optionMap
  have hu : u none = none := rfl
  have he : sameRows (Prod.fst ∘ p) (u ∘ (Prod.fst ∘ q)) := by
    refine ⟨fun i j ↦ (ha.1.1 i j).trans u.injective.eq_iff.symm,?_⟩
    intro i
    exact (ha.1.2 i).trans (show _ ↔ u ((q i).1) = u none from u.injective.eq_iff.symm)
  obtain ⟨r,hr,er⟩ := he.extend (by omega)
  obtain ⟨s,es⟩ := ha.2.extend hm
  have et : Prod.map u (Function.Embedding.refl (Fin m)) ∘ (q ∘ z) =
      Prod.map r s ∘ (p ∘ z) := by
    funext i
    exact Prod.ext (congrFun er (z i)).symm (congrFun es (z i)).symm
  rw [← modelTerm_map u (.refl _) hu,et,modelTerm_map r s hr]

theorem sum_patterns (hm : 3 ≤ m) (hh : h < m) (hk : k < m) (hb : b ∈ Icc 1 3)
    (z : Fin n → Fin b) :
    (∑ q : Fin b → Index m k with Function.Injective q, weightedJet h (q ∘ z)) =
      ∑ p ∈ patterns b, choices m k p * modelTerm m k h (p ∘ z) := by
  simp_rw [← choices_eq,sum_mul]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases hq : Function.Injective q
  · obtain ⟨p,⟨hp,ha⟩,hu⟩ := unique_pattern hb q hq
    rw [ite_eq_left hq,sum_eq_single_of_mem p hp,ite_eq_left ha,one_mul]
    · exact (modelTerm_eq hh hk _).symm.trans (model_agrees hm ha h z)
    intro t ht hn
    rw [ite_eq_right (show ¬agrees t q from fun he ↦ hn (hu t ⟨ht,he⟩)),zero_mul]
  rw [ite_eq_right hq]
  symm
  apply sum_eq_zero
  intro p hp
  have ha : ¬agrees p q :=
    fun he ↦ hq ((agrees_inj he).mp (mem_patterns.mp hp).2.2)
  rw [ite_eq_right ha,zero_mul]

def patternSum (m k h n b : ℕ) :=
  ∑ z ∈ shapes b n, (n.factorial : ℂ) / orderFactor z *
    ∑ p ∈ patterns b, choices m k p * modelTerm m k h (p ∘ z)

def compressedJet (m k h n : ℕ) :=
  patternSum m k h n 1 + patternSum m k h n 2 / 2 + patternSum m k h n 3 / 6

theorem shape_patterns (hm : 3 ≤ m) (hh : h < m) (hk : k < m) (hb : b ∈ Icc 1 3) (n : ℕ) :
    shapeJet m k h n b = patternSum m k h n b := by
  unfold shapeJet patternSum
  simp_rw [sum_patterns hm hh hk hb]

theorem arithmetic_compressed (hm : 3 ≤ m) (hh : h < m) (hk : k < m) :
    arithmeticJet m k h = compressedJet m k h := by
  funext n
  rw [arithmeticJet,compressedJet,
    shape_patterns hm hh hk (by decide : 1 ∈ Icc 1 3),
    shape_patterns hm hh hk (by decide : 2 ∈ Icc 1 3),
    shape_patterns hm hh hk (by decide : 3 ∈ Icc 1 3)]

def CompressedEstimate : Prop :=
  ∃ r : ℕ → ℝ, Tendsto (fun m : ℕ ↦ (m:ℝ)*r m) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∀ k h : ℕ, h < m → 0 < k → k+1 < m →
      ‖logPolynomial (compressedJet m k h) - correction m k h‖ ≤ r m

theorem arithmetic_of_compressed (hc : CompressedEstimate) : ArithmeticEstimate := by
  obtain ⟨r,hr,he⟩ := hc
  refine ⟨r,hr,?_⟩
  filter_upwards [he,eventually_ge_atTop 3] with m he hm k h hh hk hu
  rw [arithmetic_compressed hm hh (by omega)]
  exact he k h hh hk hu

theorem statement_of_compressed (hc : CompressedEstimate) (hd : DependenceEstimate) : Statement :=
  statement_of_arithmetic (arithmetic_of_compressed hc) hd

end
end
end Sudoku.Rect
