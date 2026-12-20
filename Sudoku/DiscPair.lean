module

public import Sudoku.PairMinor
public import Sudoku.MaskGauge

/-! # Two marks: a uniform extra inverse power off the diagonal -/

namespace Sudoku.Network
@[expose] public section
open Finset Real Mesh Metric AnalyticWeights Masking
noncomputable section
variable {m n : ℕ} {z u : Cell m → ℂ} {F : Finset (Cell m)}

def centredRatio (z : Cell m → ℂ) (I : Finset (Fin m)) (v : Fin m → Fin m) :=
  (markedMatrix z (marginal z) I v).permanent / (permMatrix z).permanent

namespace PairMinor

theorem rescale_ratio (z : Cell m → ℂ) {a b : Fin m → ℂ}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (I : Finset (Fin m)) (v : Fin m → Fin m) :
    centredRatio (rescale z a b) I v = centredRatio z I v := by
  have h₁ := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) ↦ ha i)
  have h₂ := prod_ne_zero_iff.mpr (fun j (_ : j ∈ univ) ↦ hb j)
  have hc : marginal (rescale z a b) = marginal z := by
    funext i j
    simp only [marginal,spike,marked_rescale,permanent_rescale,mul_div_mul_right _ _ h₂,
      mul_div_mul_right _ _ h₁]
  simp only [centredRatio,hc,marked_rescale,permanent_rescale,mul_div_mul_right _ _ h₂,
    mul_div_mul_right _ _ h₁]

theorem collapse {z : Cell (n+1) → ℂ} (hp : (permMatrix z).permanent ≠ 0)
    {j k : Fin (n+1)} (hj : j ≠ k) (v : Fin (n+1) → Fin (n+1)) :
    (markedMatrix z (marginal z) {j,k} v).permanent =
      z (j,v j) * (minor (markedMatrix z (marginal z) {k} v) (v j) j).permanent := by
  let B := markedMatrix z (marginal z) {k} v
  have he (r c) (hc : c ≠ j) : B r c = markedMatrix z (marginal z) {j,k} v r c := by
    simp [B,markedMatrix,hc]
  have hb : B.permanent = 0 := marginal_single hp (card_singleton _) _
  rw [expand_change he]
  have ht : ∀ i, markedMatrix z (marginal z) {j,k} v i j =
      (if i = v j then z (j,v j) else 0) - marginal z j (v j) * B i j := by
    intro i
    by_cases hi : i = v j <;> simp [markedMatrix,B,hj,hi] <;> ring
  simp only [ht,sub_mul,ite_mul,zero_mul,mul_assoc,sum_sub_distrib,sum_ite_eq',
    mem_univ,ite_true,← mul_sum,← expand_column B j,hb,mul_zero,sub_zero,B]

private theorem slot {i j : Fin (n+1)} (h : i ≠ j) : ∃ l : Fin n, j = skip i l := by
  have hn : Equiv.swap 0 i j ≠ 0 := fun he ↦ h (by
    apply (Equiv.swap 0 i).injective; rw [he, Equiv.swap_apply_right])
  obtain ⟨l,hl⟩ := Fin.exists_succ_eq_of_ne_zero hn
  exact ⟨l, by rw [skip, hl, Equiv.swap_apply_self]⟩

theorem distinct (ha : Regular (permMatrix z) 3) {j k : Fin m} (hj : j ≠ k)
    (v : Fin m → Fin m) (hv : v j ≠ v k) :
    ‖centredRatio z {j,k} v‖ ≤ 4 * 10^14 / (m:ℝ)^3 := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ n =>
    let M := ((n+1:ℕ):ℝ)
    let A := permMatrix z
    let B := markedMatrix z (marginal z) {k} v
    have hz (i l) : ‖z (l,i)‖ ≤ 4 := by
      have ht := norm_le_norm_sub_add (A i l) 1
      rw [norm_one] at ht
      exact ht.trans (by linarith [show ‖A i l - 1‖ ≤ 3 from ha.residual.near i l])
    have hc : M * ‖marginal z k (v k)‖ ≤ 512 := by
      have he := envelope_minor (M/128) A (v k) k
      rw [ha.budget.attain (by positivity) (by ring)] at he
      have hu := (mul_le_mul_of_nonneg_left (norm_le_envelope _ _) (by unfold M; positivity :
        0 ≤ M/128)).trans he
      rw [marginal,spike_minor,norm_div,norm_mul,← mul_div_assoc,
        div_le_iff₀ (norm_pos_iff.mpr ha.nonzero)]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hz _ _) (norm_nonneg _))
        (by unfold M; positivity)).trans
      unfold A at *
      linarith only [hu]
    have hi : M * ‖B (v j) k‖ ≤ 4096 := by
      simp only [B,markedMatrix,Matrix.of_apply,mem_singleton,ite_true,ite_eq_right hv,
        zero_sub,norm_mul,norm_neg]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hz _ _) (norm_nonneg _))
        (by unfold M; positivity)).trans
      linarith
    have hs : ∑ i, ‖B i k‖ ≤ 4096 := by
      simp only [B,markedMatrix,Matrix.of_apply,mem_singleton,ite_true,norm_mul]
      apply (sum_le_sum fun i _ ↦ mul_le_mul (hz i k) (norm_sub_le _ _)
        (norm_nonneg _) (by norm_num)).trans
      rw [← mul_sum]
      simp only [sum_add_distrib,apply_ite norm,norm_one,norm_zero,sum_ite_eq',
        mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold M at hc
      linarith
    obtain ⟨l,hl⟩ := slot hj
    have ht : M^3 * ‖(minor B (v j) j).permanent‖ ≤ 10^14 * ‖A.permanent‖ := by
      apply deleted ha _ _ l
      · intro r c h
        rw [← hl] at h
        simp [B,markedMatrix,permMatrix,h]
      · exact marginal_single ha.nonzero (card_singleton _) _
      · rwa [← hl]
      · rwa [← hl]
    rw [centredRatio,collapse ha.nonzero hj,norm_div,norm_mul,
      div_le_div_iff₀ (norm_pos_iff.mpr ha.nonzero) (by positivity)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hz _ _) (norm_nonneg _))
      (by positivity)).trans
    unfold M A B at ht
    linarith only [ht]

theorem off_diagonal (hm : 0 < m) (hg : 10^16 ≤ growth m)
    (hf : F.card < cutoff m) (hu : ∀ e, ‖u e‖ = 1) (hz : inside 1 (radius m) z)
    {j k : Fin m} (hj : j ≠ k) (v : Fin m → Fin m) (hv : v j ≠ v k) :
    ‖centredRatio (freeze F u z) {j,k} v‖ ≤ 4 * 10^14 / (m:ℝ)^3 := by
  have hr : 0 < radius m := by unfold radius growth; positivity
  have ht : 64*radius m + 3*F.card/(m:ℝ) ≤ 1/45056 := by linarith [enlarged_cutoff hg hf]
  have hn (e) (he : e ∉ F) : ‖freeze F u z e - 1‖ ≤ 64*radius m := by
    simpa [freeze,he,dist_eq_norm_sub] using (mem_ball.mp (hz e)).le
  have hb (e) (he : e ∈ F) : ‖freeze F u z e‖ ≤ 11/10 := by simp [freeze,he,hu]; norm_num
  obtain ⟨a,b,hs,h₁,h₂⟩ := scale_exceptions hm (by positivity) F hn hb (by linarith)
  obtain ⟨ha,hb'⟩ := hs.nonzero (by linarith)
  rw [← rescale_ratio _ ha hb']
  apply distinct _ hj v hv
  apply (regular_pair ⟨hs.rows,hs.cols⟩ _ (hs.lineBound ht
    (lineBound_exceptions hm (by positivity) F hn hb))).1
  intro e
  by_cases he : e ∈ F
  · exact h₂ e he
  linarith [h₁ e he]

end PairMinor

namespace Disc

def prize (z : Cell m → ℂ) (a : ℕ) (y : Fin m) :=
  if a = 2 then 1 / √m else NearDisc.free z a y

def reserve (m a : ℕ) : ℝ :=
  if a = 2 then 3 else 10^18 * (a + growth m ^ 2)

theorem prize_nn (z : Cell m → ℂ) (a : ℕ) (y : Fin m) : 0 ≤ prize z a y := by
  unfold prize NearDisc.free letterWeight Plan.variation
  split <;> positivity

structure Good (z : Cell m → ℂ) : Prop where
  near : NearDisc z
  squares : ∀ a : ℕ, (a:ℝ) + ∑ y, (prize z a y)^2 ≤ reserve m a
  pair : ∀ {j k : Fin m}, j ≠ k → ∀ v : Fin m → Fin m, v j ≠ v k →
    ‖centredRatio z {j,k} v‖ ≤ 4 * 10^14 / (m:ℝ)^3

theorem good_freeze (hm : 2 ≤ m) (hg : 10^16 ≤ growth m)
    (hf : F.card < cutoff m) (hu : ∀ e, ‖u e‖ = 1) (hz : inside 1 (radius m) z) :
    Good (freeze F u z) := by
  have hm' : 0 < m := by omega
  refine ⟨near_freeze hm hg hf hu hz,?_,fun hj v ↦ PairMinor.off_diagonal hm' hg hf hu hz hj v⟩
  intro a
  by_cases ha : a = 2
  · simp only [prize,reserve,ha,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      div_pow,one_pow,sq_sqrt (Nat.cast_nonneg m),mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    norm_num
  simp only [prize,reserve,ha,ite_false]
  exact NearDisc.free_squares hm' hg hf hu hz _

theorem Good.estimate (h : Good z) (I : Finset (Fin m)) (v : Fin m → Fin m) :
    ‖centredRatio z I v‖ ≤ (NearDisc.cost / m)^I.card * soloProduct (prize z I.card) I v := by
  by_cases ha : I.card = 2
  · obtain ⟨j,k,hjk,rfl⟩ := card_eq_two.mp ha
    have hm : 0 < m := Fin.pos j
    by_cases hv : v j = v k
    · have hs : solos {j,k} v = ∅ := by
        ext i
        simp only [solos,mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false]
        rintro ⟨rfl|rfl,h'⟩
        · exact hjk (h' k (Or.inr rfl) hv.symm).symm
        · exact hjk (h' j (Or.inl rfl) hv)
      simpa only [centredRatio,soloProduct,hs,prod_empty] using h.near.letters {j,k} v
    have hs : solos {j,k} v = {j,k} := by
      apply filter_true_of_mem
      intro i hi l hl e
      simp only [mem_insert,mem_singleton] at hi hl
      rcases hi with rfl | rfl <;> rcases hl with rfl | rfl <;> simp_all
    apply (h.pair hjk v hv).trans
    rw [ha,soloProduct,hs,prod_pair hjk]
    simp only [prize,ite_true,← sq,div_pow,one_pow,sq_sqrt (Nat.cast_nonneg m)]
    unfold NearDisc.cost Plan.constant
    field_simp
    norm_num
  rw [show prize z I.card = NearDisc.free z I.card by funext y; simp [prize,ha]]
  exact h.near.letters _ _

end Disc
end
end
end Sudoku.Network
