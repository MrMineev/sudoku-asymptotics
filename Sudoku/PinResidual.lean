module

public import Sudoku.PinGauge

/-! # Exact row centres on the best minor, with errors only on extra deletions -/

namespace Sudoku.Pinning
@[expose] public section
open Finset Real Network Mesh Masking
open scoped Classical
noncomputable section
variable {m k : ℕ} {H : Finset (Fin m)} {z : Cell m → ℂ} {u v : Fin k ↪ Fin m}

def exactOn (u : Fin k ↪ Fin m) (z : Cell m → ℂ) : Centres m :=
  fun i y ↦ if i ∈ univ.map u then z (i,y) / ∑ j, z (i,j) else 0

def deleted (u : Fin k ↪ Fin m) (i : Fin m) : ℝ := if i ∈ univ.map u then 0 else m

theorem deleted_sum (s : Best H z u v) :
    ∑ i, unpaid H (deleted u) i = ((m-H.card-k:ℕ):ℝ) * m := by
  have he (i) : unpaid H (deleted u) i = if i ∈ (H ∪ univ.map u)ᶜ then (m:ℝ) else 0 := by
    by_cases h : i ∈ H <;> by_cases h' : i ∈ univ.map u <;> simp [unpaid,deleted,h,h']
  have hd : Disjoint H (univ.map u) := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨l,_,rfl⟩ := mem_map.mp h
    exact s.avoids l hi
  simp_rw [he]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card_compl,
    card_union_of_disjoint hd,card_map,card_univ,Fintype.card_fin,Fintype.card_fin,Nat.sub_add_eq]

theorem exact_estimate (hm : 0 < m) (hh : 2*H.card ≤ m) (s : Best H z u v)
    (hz : ∀ e, ‖z e‖ = 1) (hk : 0 < k) (hkm : 4*m ≤ 5*k)
    (hd : deviation (block z u v) ≤ k / 16) :
    Estimate z (exactOn u z) (deleted u) H ((m-H.card).factorial * score H z u v) := by
  have hs (i) : (m:ℝ)/10 ≤ ‖∑ j, z (u i,j)‖ := s.row_sum hz hk hkm hd i
  have hp (i) : 0 < ‖∑ j, z (u i,j)‖ := lt_of_lt_of_le (by positivity) (hs i)
  refine ⟨hz,?_,?_,fun i ↦ by unfold deleted; split <;> positivity,s.minors hh,
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (exp_pos _).le s.pos.le)⟩
  · intro i y
    unfold exactOn
    split
    · rename_i hi
      obtain ⟨l,_,rfl⟩ := mem_map.mp hi
      rw [norm_div,hz,← mul_div_assoc,mul_one,div_le_iff₀ (hp l)]
      linarith [hs l]
    simp
  intro i y
  unfold Network.residual exactOn deleted
  split
  · rename_i hi
    obtain ⟨l,_,rfl⟩ := mem_map.mp hi
    rw [div_mul_cancel₀ _ (norm_pos_iff.mp (hp l)),sub_self,norm_zero]
    exact sqrt_nonneg _
  rw [zero_mul,sub_zero,hz,div_self (by positivity : (m:ℝ) ≠ 0),sqrt_one]

theorem linear_estimate (hm : 0 < m) (hh : 2*H.card ≤ m) (s : Best H z u v)
    (hz : ∀ e, ‖z e‖ = 1) :
    Estimate z (linearCentre z) (rowError z) H ((m-H.card).factorial * score H z u v) := by
  refine ⟨hz,?_,linear_residual hm hz,rowError_nn z,s.minors hh,
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (exp_pos _).le s.pos.le)⟩
  intro i y
  rw [linearCentre,norm_div,hz,Complex.norm_natCast,mul_div_cancel₀ _ (by positivity)]
  norm_num

theorem spectrum_rescale (z : Cell m → ℂ) {a b : Fin m → ℂ}
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ j, ‖b j‖ = 1) (c : Centres m) (x : Weight m) :
    spectrum x (rescale z a b) c = spectrum x z c := by
  have h₁ := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) ↦
    show a i ≠ 0 from norm_ne_zero_iff.mp (by simp [ha]))
  have h₂ := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) ↦
    show b i ≠ 0 from norm_ne_zero_iff.mp (by simp [hb]))
  have he (r : Sample m) : frequencyWeight (rescale z a b) r = frequencyWeight z r := by
    rw [frequencyWeight,frequencyWeight,prod_div_distrib,prod_div_distrib,rescale_denominator,
      profile_monomial,profile_monomial]
    have hf (s) : ∏ i, b (r s i) = ∏ i, b i := Equiv.prod_comp (r s) b
    simp only [rescale,prod_mul_distrib,hf,prod_const,card_univ,Symbol,Fintype.card_fin,
      prod_pow,mul_div_mul_right _ _ (pow_ne_zero _ h₂),mul_div_mul_right _ _ (pow_ne_zero _ h₁)]
  simp only [spectrum,he]

theorem block_gauge (hz : ∀ e, ‖z e‖ = 1) (u v : Fin k ↪ Fin m) :
    ∃ a b : Fin m → ℂ, (∀ i, ‖a i‖ = 1) ∧ (∀ j, ‖b j‖ = 1) ∧
      deviation (block (rescale z a b) u v) ≤ 512 * decay (block z u v) + 1 := by
  rcases k with _|k
  · exact ⟨fun _ ↦ 1,fun _ ↦ 1,fun _ ↦ norm_one,fun _ ↦ norm_one,by simp [deviation,decay]⟩
  obtain ⟨a,b,ha,hb,hd⟩ := near_gauge (Nat.succ_pos k)
    (show ∀ e, ‖block z u v e‖ = 1 from fun e ↦ hz _)
  obtain ⟨a',ha',ea⟩ := extend_line u a ha
  obtain ⟨b',hb',eb⟩ := extend_line v b hb
  exact ⟨a',b',ha',hb',by simpa [deviation,block,rescale,ea,eb] using hd⟩

end
end
end Sudoku.Pinning
