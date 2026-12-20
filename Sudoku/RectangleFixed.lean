module

public import Sudoku.RectangleSlot
public import Sudoku.PinMesh
import Mathlib.Tactic.Ring

/-! # Padded Fourier frames with the same pinned slots at every symbol -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Network.Masking
open scoped Classical
noncomputable section
variable {m k h : ℕ} {d : Fin m} {hk : k ≤ m} {b : Fin k → Bool}

def fixedRows (hk : k ≤ m) (d : Fin m) (b : Fin k → Bool) :=
  insert d ((pinned b).map (slotMap hk))

theorem off_slot (hd : slot (slotMap hk) d = none) (i : Fin k) : slotMap hk i ≠ d :=
  fun h ↦ by cases hd.symm.trans ((slot_some _ _ _).mpr h)

theorem fixed_card (hd : slot (slotMap hk) d = none) (b : Fin k → Bool) :
    (fixedRows hk d b).card = (pinned b).card + 1 := by
  rw [fixedRows,card_insert_of_notMem,card_map]
  simp [mem_map,off_slot hd]

theorem fixed_allowed (hd : slot (slotMap hk) d = none) {p : Marks m k}
    (hp : p ∈ admissibleMarks m b) : pad hk p ∈ Pinning.allowed (fixedRows hk d b) := by
  obtain ⟨hl,hp⟩ := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := (splitRows hk).surjective j
    cases i with
    | inl i => rw [pad_left]; exact hl i
    | inr i => simp
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · obtain ⟨i,hi⟩ := (splitRows hk).surjective j
    cases i with
    | inl i => exact (off_slot hd i hi).elim
    | inr i => rw [← hi,pad_right]
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  exact (pad_left hk p i).trans (hp i hi)

abbrev Assign (m : ℕ) := Symbol m → Fin m → Fin m

def fill (hk : k ≤ m) (y : Labels m k) (j : Symbol m → Fin m) : Assign m :=
  fun s i ↦ (slot (slotMap hk) i).elim (j s) (fun t ↦ (y t).val s)

def pulled (hk : k ≤ m) (c : Centres m) : Centre m k := fun i ↦ c (slotMap hk i)

def request (hk : k ≤ m) (y : Labels m k) (s : Symbol m) (i : Fin m) :=
  (slot (slotMap hk) i).elim i (fun t ↦ (y t).val s)

def fixedFactor (hk : k ≤ m) (H : Finset (Fin m)) (u : Assign m)
    (z : Cell m → ℂ) (c : Centres m) (p : Marks m k) (y : Labels m k) (s : Symbol m) :=
  (Pinning.force H (u s) (markedMatrix z c (Network.active (pad hk p) s)
    (request hk y s))).permanent

theorem fixed_eq (hd : slot (slotMap hk) d = none) (b : Fin k → Bool) (y : Labels m k)
    (j : Symbol m → Fin m) (z : Array m k) (c : Centres m) (p : Marks m k)
    (x : Labels m k) (s : Symbol m) :
    (fixSlot (permMatrix (unfoldRows (slotMap hk)
      (modify z (insertions b y (pulled hk c) p x s)))) d (j s)).permanent =
    fixedFactor hk (fixedRows hk d b) (fill hk y j) (unfoldRows (slotMap hk) z) c p x s := by
  unfold fixedFactor
  apply congrArg Matrix.permanent
  ext r i
  cases he : slot (slotMap hk) i with
  | some t =>
    obtain rfl := (slot_some _ _ _).mp he
    simp only [fixSlot,Matrix.of_apply,off_slot hd,false_and,ite_false,permMatrix,unfoldRows,
      he,modify,Pinning.force,markedMatrix,fill,request,Option.elim_some,active_left,fixedRows,
      mem_insert,mem_map,pinned,mem_filter,mem_univ,true_and,EmbeddingLike.apply_eq_iff_eq,
      exists_eq_right,false_or,insertions,pulled]
    simp only [eq_comm (a := (y t).val s),mul_left_comm]
  | none =>
    have hn (t : Fin k) : slotMap hk t ≠ i := off_slot he t
    have ha : i ∉ Network.active (pad hk p) s := fun hi ↦ by
      obtain ⟨t,ht⟩ := active_range hk p s hi; exact hn t ht
    simp [fixSlot,permMatrix,unfoldRows,he,modify,Pinning.force,markedMatrix,ha,fill,
      fixedRows,mem_map,hn]
    split_ifs <;> simp_all

def fixedVector (hk : k ≤ m) (H : Finset (Fin m)) (u : Assign m)
    (z : Cell m → ℂ) (c : Centres m) : Tests m k :=
  fun p x ↦ ∑ y, (∏ s, fixedFactor hk H u z c p y s) * response p x y

theorem fixed_rescale (hk : k ≤ m) (H : Finset (Fin m)) (u : Assign m)
    (z : Cell m → ℂ) (c : Centres m) {a b : Fin m → ℂ}
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (P : Finset (Marks m k)) :
    size P (fixedVector hk H u (rescale z a b) c) = size P (fixedVector hk H u z c) := by
  let t := (∏ i, a i) * ∏ j, b j
  have he (p : Marks m k) (y : Labels m k) (s : Symbol m) :
      fixedFactor hk H u (rescale z a b) c p y s = t * fixedFactor hk H u z c p y s := by
    let M := Pinning.force H (u s) (markedMatrix z c (Network.active (pad hk p) s)
      (request hk y s))
    let w : Cell m → ℂ := fun e ↦ M e.2 e.1
    have hh : Pinning.force H (u s) (markedMatrix (rescale z a b) c
        (Network.active (pad hk p) s) (request hk y s)) = permMatrix (rescale w a b) := by
      ext; simp only [permMatrix,rescale,w,M,Pinning.force,Matrix.of_apply,markedMatrix]; ring
    rw [fixedFactor,hh,permanent_rescale]
    change M.permanent * _ * _ = t * M.permanent
    unfold t; ring
  have h : fixedVector hk H u (rescale z a b) c = t^(m^2) • fixedVector hk H u z c := by
    funext p x
    simp only [fixedVector,he,prod_mul_distrib,prod_const,card_univ,Symbol,Fintype.card_fin,
      mul_assoc,← mul_sum,Pi.smul_apply,smul_eq_mul]
  rw [h,size_smul]
  simp [t,norm_prod,ha,hb]

theorem weighted_pin_size (hd : slot (slotMap hk) d = none) (b : Fin k → Bool)
    (f : Placement m h) (y : Labels m k) {z : Array m k} (hz : ∀ e, ‖z e‖ = 1)
    (c : Centres m) (P : Finset (Marks m k)) (B : ℝ)
    (hb : ∀ w : Symbol m → Fin m → ℂ, (∀ s, ∑ j, ‖w s j‖ = 1) →
      (∀ s j, permits f s j → ‖w s j‖ ≤ (m:ℝ)⁻¹) →
      ∑ j, (∏ s, ‖w s (j s)‖) * size P (fixedVector hk (fixedRows hk d b)
        (fill hk y j) (unfoldRows (slotMap hk) z) c) ≤ B) :
    size P (atPhase f (pinWeight b y) z (pulled hk c)) ≤
      (Fintype.card (Draw f k) : ℝ) * (Fintype.card (X m):ℝ) ^ (pinned b).card /
        ((m-1).factorial:ℝ)^(m^2) * B := by
  choose w hw hu he using fun s ↦ dummy_weights f s _ hd (z := z) (fun j ↦ hz (none,j))
  let V := fun j ↦ fixedVector hk (fixedRows hk d b) (fill hk y j) (unfoldRows (slotMap hk) z) c
  let W := fun j : Symbol m → Fin m ↦ ∏ s, w s (j s)
  let a := (Fintype.card (Draw f k) : ℂ) * (Fintype.card (X m):ℂ) ^ (pinned b).card /
    monomial z (target m k h)
  have hf : atPhase f (pinWeight b y) z (pulled hk c) =
      (a / ((m-1).factorial:ℂ)^(m^2)) • ∑ j, W j • V j := by
    funext p x
    rw [pin_phase]
    simp only [markedFactors,he,Fintype.prod_sum,prod_mul_distrib,prod_div_distrib,
      prod_const,card_univ,Symbol,Fintype.card_fin,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
      V,fixedVector,W,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro u _
    have ht (s) : (fixSlot (permMatrix (unfoldRows (slotMap hk)
        (modify z (insertions b y (pulled hk c) p u s)))) d (j s)).permanent =
        fixedFactor hk (fixedRows hk d b) (fill hk y j) (unfoldRows (slotMap hk) z) c p u s :=
      fixed_eq hd b y j z c p u s
    simp only [ht,a]
    ring
  rw [hf,size_smul,norm_div,norm_pow,Complex.norm_natCast,
    show ‖a‖ = (Fintype.card (Draw f k) : ℝ) * (Fintype.card (X m):ℝ) ^ (pinned b).card by
      simp [a,monomial,norm_prod,hz]]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (size_sum _ _ _).trans
  simpa only [size_smul,W,V,norm_prod] using hb w hw hu

theorem pin_size (hd : slot (slotMap hk) d = none) (b : Fin k → Bool)
    (f : Placement m h) (y : Labels m k) {z : Array m k} (hz : ∀ e, ‖z e‖ = 1)
    (c : Centres m) (P : Finset (Marks m k)) (B : ℝ)
    (hb : ∀ u, size P (fixedVector hk (fixedRows hk d b) u (unfoldRows (slotMap hk) z) c) ≤ B) :
    size P (atPhase f (pinWeight b y) z (pulled hk c)) ≤
      (Fintype.card (Draw f k) : ℝ) * (Fintype.card (X m):ℝ) ^ (pinned b).card /
        ((m-1).factorial:ℝ)^(m^2) * B := by
  apply weighted_pin_size hd b f y hz c P B
  intro w hw _
  apply (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hb (fill hk y j))
    (prod_nonneg fun s _ ↦ norm_nonneg (w s (j s)))).trans_eq
  rw [← sum_mul,← Fintype.prod_sum (fun s j ↦ ‖w s j‖)]
  simp [hw]

end
end
end Sudoku.Rect.Stack
