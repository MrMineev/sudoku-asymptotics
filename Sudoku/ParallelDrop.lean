module

public import Sudoku.MaskCount

/-! # Deleting two parallel edges at fixed margins -/

namespace Sudoku.Network.Parallel
@[expose] public section
open Finset Masking
open scoped Classical
noncomputable section
variable {m T A : ℕ} {p : Mask m} {i j : Fin m} {s r : Symbol m}
  {t : Fin m → ℕ} {k : Symbol m → ℕ}

structure DoubleEdge (T : ℕ) (p : Mask m) (i j : Fin m) (s r : Symbol m) : Prop where
  rows : i ≠ j
  cols : s ≠ r
  left : (p i).card ≤ T
  right : (p j).card ≤ T
  first : active p s = {i,j}
  second : active p r = {i,j}

def twins (T : ℕ) (p : Mask m) :=
  univ.filter fun s ↦ ∃ i j r, DoubleEdge T p i j s r

theorem incidence : i ∈ active p s ↔ s ∈ p i := by simp [active]

theorem drop_size (p : Mask m) (i j : Fin m) (s : Symbol m) :
    (drop p i s j).card ≤ (p j).card := by
  unfold drop
  split
  · exact card_le_card (erase_subset ..)
  exact le_rfl

theorem twins_drop (T : ℕ) (h : s ∈ p i) (ht : (p i).card ≤ T) :
    (twins T p).card ≤ (twins T (drop p i s)).card + T := by
  have he : twins T p ⊆ twins T (drop p i s) ∪ p i := by
    intro a ha
    apply mem_union.mpr
    by_cases hi : a ∈ p i
    · exact Or.inr hi
    obtain ⟨x,y,b,hb⟩ := (mem_filter.mp ha).2
    have hn : a ≠ s := fun e ↦ hi (e.symm ▸ h)
    have hn' : b ≠ s := by
      rintro rfl
      exact hi (incidence.mp (by rw [hb.first,← hb.second]; exact incidence.mpr h))
    exact Or.inl (mem_filter.mpr ⟨mem_univ _,x,y,b,hb.rows,hb.cols,
      (drop_size ..).trans hb.left,(drop_size ..).trans hb.right,
      by rw [drop_active,ite_eq_right hn,hb.first],
      by rw [drop_active,ite_eq_right hn',hb.second]⟩)
  exact (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left ht _))

def peel (P : Finset (Mask m)) (i : Fin m) (s : Symbol m) := P.image fun p ↦ drop p i s

def count (P : Finset (Mask m)) (t : Fin m → ℕ) (k : Symbol m → ℕ) :=
  P.card * facts t * facts k

theorem peel_count {P : Finset (Mask m)} (hp : P.Nonempty) (hf : P ⊆ family t k)
    (h : ∀ p ∈ P, s ∈ p i) :
    peel P i s ⊆ family (dec t i) (dec k s) ∧
    (∑ a, dec t i a) + 1 = ∑ a, t a ∧ (∑ b, dec k s b) + 1 = ∑ b, k b ∧
    count P t k = count (peel P i s) (dec t i) (dec k s) * t i * k s := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨hr,hc⟩ := (mem_filter.mp (hf hp)).2
  have hi : 0 < t i := by rw [← hr]; exact card_pos.mpr ⟨s,h p hp⟩
  have hs : 0 < k s := by rw [← hc]; exact card_pos.mpr ⟨i,incidence.mpr (h p hp)⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun x hx ↦ drop_mem (hf hx) (h x hx)
  · rw [dec_sum hi,Nat.sub_add_cancel (hi.trans_le (single_le_sum (by intros; omega) (mem_univ i)))]
  · rw [dec_sum hs,Nat.sub_add_cancel (hs.trans_le (single_le_sum (by intros; omega) (mem_univ s)))]
  have he : (peel P i s).card = P.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    funext a
    have hu := congrFun e a
    by_cases ha : a = i
    · subst a
      simpa [drop,insert_erase (h x hx),insert_erase (h y hy)] using congrArg (insert s) hu
    simpa [drop,ha] using hu
  rw [count,count,he,facts_step hi,facts_step hs]
  ring

theorem dec_le {α : Type} (f : α → ℕ) (a : α) : dec f a ≤ f := by
  intro b
  unfold dec
  split
  · exact Nat.sub_le _ _
  exact le_rfl

theorem peel_twice {P : Finset (Mask m)} (hp : P.Nonempty) (hf : P ⊆ family t k)
    (h : ∀ p ∈ P, active p s = {i,j}) (hij : i ≠ j) (hi : t i ≤ T) (hj : t j ≤ T) :
    ∃ t' k', t' ≤ t ∧ k' ≤ k ∧ peel (peel P i s) j s ⊆ family t' k' ∧
      (∑ a, t' a) + 2 = ∑ a, t a ∧ (∑ b, k' b) + 2 = ∑ b, k b ∧
      count P t k ≤ count (peel (peel P i s) j s) t' k' * (t i * t j * k s * 2) ∧
      ∀ p ∈ P, (twins T p).card ≤ (twins T (drop (drop p i s) j s)).card + 2*T := by
  have h₁ (x) (hx : x ∈ P) : s ∈ x i := incidence.mp (by rw [h x hx]; simp)
  have h₂ (x) (hx : x ∈ P) : s ∈ drop x i s j := by
    rw [← incidence,drop_active,ite_eq_left rfl,h x hx]
    simp [hij.symm]
  obtain ⟨hf₁,ha,hb,hc⟩ := peel_count hp hf h₁
  have h' (x) (hx : x ∈ peel P i s) : s ∈ x j := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact h₂ y hy
  obtain ⟨hf₂,hd,he,hu⟩ := peel_count (P := peel P i s) (hp.image _) hf₁ h'
  refine ⟨_,_,(dec_le _ j).trans (dec_le t i),(dec_le _ s).trans (dec_le k s),hf₂,
    by omega,by omega,?_,?_⟩
  · obtain ⟨x,hx⟩ := hp
    have hs : k s = 2 := by rw [← (mem_filter.mp (hf hx)).2.2 s,h x hx,card_pair hij]
    rw [hc,hu,show dec t i j = t j by simp [dec,hij.symm],show dec k s s = 1 by simp [dec,hs]]
    ring_nf
    omega
  intro x hx
  have hr := (mem_filter.mp (hf hx)).2.1
  have h₃ := twins_drop T (h₁ x hx) ((hr i).le.trans hi)
  have h₄ := twins_drop T (h₂ x hx) ((drop_size ..).trans ((hr j).le.trans hj))
  omega

theorem remove_edge {P : Finset (Mask m)} (hp : P.Nonempty) (hf : P ⊆ family t k)
    (ht : ∑ a, t a = A) (hk : ∑ b, k b = A) (h : ∀ p ∈ P, DoubleEdge T p i j s r) :
    ∃ Q : Finset (Mask m), ∃ t' k', Q ⊆ family t' k' ∧
      (∑ a, t' a) + 4 = A ∧ (∑ b, k' b) + 4 = A ∧
      count P t k ≤ count Q t' k' * (4*T^2) * t i * t j * k s * k r ∧
      ∀ y ∈ Q, ∃ x ∈ P, (twins T x).card ≤ (twins T y).card + 4*T := by
  obtain ⟨x,hx⟩ := hp
  have he := h x hx
  have hr := (mem_filter.mp (hf hx)).2.1
  have hi := (hr i).ge.trans he.left
  have hj := (hr j).ge.trans he.right
  obtain ⟨u,v,hu,hv,hf',ht',hk',hc,hd⟩ := peel_twice ⟨x,hx⟩ hf
    (fun y hy ↦ (h y hy).first) he.rows hi hj
  have h' (y) (hy : y ∈ peel (peel P i s) j s) : active y r = {i,j} := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    simp only [drop_active,ite_eq_right he.cols.symm,(h w hw).second]
  have hp' : P.Nonempty := ⟨x,hx⟩
  obtain ⟨u',v',_,_,hf'',ht'',hk'',hc',hd'⟩ := peel_twice
    (P := peel (peel P i s) j s) ((hp'.image _).image _) hf' h' he.rows
    ((hu i).trans hi) ((hu j).trans hj)
  refine ⟨_,_,_,hf'',by omega,by omega,?_,?_⟩
  · apply hc.trans
    apply (Nat.mul_le_mul_right _ hc').trans
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 2
      (Nat.mul_le_mul (Nat.mul_le_mul ((hu i).trans hi) ((hu j).trans hj)) (hv r))))).trans
    exact le_of_eq (by ring)
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  have hb' := hd' b hb
  obtain ⟨c,he,rfl⟩ := mem_image.mp hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp he
  exact ⟨w,hw,by have := hd w hw; omega⟩

end
end
end Sudoku.Network.Parallel
