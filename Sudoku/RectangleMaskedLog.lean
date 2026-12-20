module

public import Sudoku.RectangleMatching
import Mathlib.Tactic.Ring

/-! # A forbidden column kills the entire mixed logarithmic derivative -/

namespace Sudoku.Rect
@[expose] public section
open Mesh Finset
open scoped Classical
noncomputable section
variable {J : Type} {m k h : ℕ}

def mask (p : J → ℂ) (w : List J) := (w.map p).prod

theorem mask_cons (p : J → ℂ) (e : J) (w : List J) :
    mask p (e :: w) = p e * mask p w := rfl

theorem split_mask (p : J → ℂ) (w : List J) (a : ℂ) (F : List J → List J → ℂ) :
    splitWords w (fun u v ↦ a * mask p u * mask p v * F u v) =
      a * mask p w * splitWords w F := by
  induction w generalizing a F with
  | nil => simp [mask,splitWords]
  | cons e w ih =>
    rw [splitWords,splitWords,mask_cons]
    simp only [mask_cons]
    have hl (u v : List J) : a * (p e * mask p u) * mask p v * F (e :: u) v =
        a * p e * mask p u * mask p v * F (e :: u) v := by ring
    have hr (u v : List J) : a * mask p u * (p e * mask p v) * F u (e :: v) =
        a * p e * mask p u * mask p v * F u (e :: v) := by ring
    simp_rw [hl,hr]
    rw [ih (a*p e) (fun u v ↦ F (e :: u) v),ih (a*p e) (fun u v ↦ F u (e :: v))]
    ring

theorem log_mask (p : J → ℂ) (A : List J → ℂ) (r : ℕ) (w : List J) :
    wordLog (fun u ↦ mask p u * A u) r w = mask p w * wordLog A r w := by
  induction r generalizing w with
  | zero => simp [wordLog]
  | succ r ih =>
    cases w with
    | nil => simp [wordLog]
    | cons e w =>
      rw [wordLog,wordLog,mul_sub,mask_cons]
      congr 1
      rw [← split_mask p w (p e)]
      apply splitWords_congr
      intro u v _
      rw [ih,mask_cons]
      split <;> ring

def enabled (f : Placement m h) (s : Symbol m) (e : Index m k) : ℂ :=
  columnMask f s e.2

theorem mask_eq (f : Placement m h) (s : Symbol m) (w : List (Index m k)) :
    mask (enabled f s) w =
      if ∀ c ∈ (w.map Prod.snd).toFinset, permits f s c then 1 else 0 := by
  induction w with
  | nil => simp [mask]
  | cons e w ih =>
    rw [mask_cons,ih]
    simp only [List.map_cons,List.toFinset_cons,forall_mem_insert,enabled,columnMask]
    by_cases hp : permits f s e.2 <;> simp [hp]

theorem masked_matching (f : Placement m h) (s : Symbol m) (w : List (Index m k)) :
    matching (size f s) (copies (size f s)) (columnMask f s) w =
      mask (enabled f s) w * symbolMatching (size f s) w := by
  rw [mask_eq]
  split
  next hp =>
    have he : falling (columnMask f s) (w.map Prod.snd) = falling (fun _ ↦ 1) (w.map Prod.snd) :=
      prod_congr rfl fun c hc ↦ by rw [columnMask,ite_eq_left (hp c hc)]
    rw [one_mul,symbolMatching,matching,matching,he]
  next hp =>
    push Not at hp
    obtain ⟨c,hc,hn⟩ := hp
    have he : falling (columnMask f s) (w.map Prod.snd) = 0 := by
      apply prod_eq_zero hc
      rw [columnMask,ite_eq_right hn,Nat.descFactorial_eq_zero_iff_lt.mpr
        (List.count_pos_iff.mpr (List.mem_toFinset.mp hc)),Nat.cast_zero]
    rw [matching,he,mul_zero,zero_div,zero_mul]

theorem log_factor_jet (hk : k < m) (f : Placement m h) (s : Symbol m)
    (w : List (Index m k)) (hw : w.length ≤ size f s) :
    wordJet (fun z ↦ Complex.log (shiftedFactor f s z)) w =
      mask (enabled f s) w * wordLog (symbolMatching (size f s)) w.length w := by
  rw [← log_mask]
  exact word_log_eq (factor_analytic f s) (factor_zero hk f s)
    (fun u hu ↦ (factor_jet hk f s u (hu.trans hw)).trans (masked_matching f s u)) w le_rfl

theorem sum_masks (f : Placement m h) (w : List (Index m k)) (g : ℕ → ℂ) :
    ∑ s, mask (enabled f s) w * g (size f s) =
      ↑(m^2-m*h) * g m + ↑(h*(m-(w.map Prod.snd).toFinset.card)) * g (m-1) := by
  let C := (w.map Prod.snd).toFinset
  let S := univ.image f
  have hs : S.card = m*h := by
    rw [card_image_of_injective _ f.injective]
    simp [Nat.mul_comm]
  let F (s : Symbol m) := mask (enabled f s) w * g (size f s)
  change ∑ s, F s = _
  rw [← sum_add_sum_compl S F,add_comm]
  congr 1
  · have he (s) (hs : s ∈ Sᶜ) : F s = g m := by
      have hn : s ∉ Set.range f := by simpa [S,Set.mem_range] using hs
      have hp : ∀ c ∈ C, permits f s c := fun _ _ p h ↦ (hn ⟨p,h⟩).elim
      unfold F
      rw [mask_eq,ite_eq_left hp,size,allowed_card,ite_eq_right hn,one_mul]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_compl,hs]
    simp [Symbol]
  · have he (p : Fin h × Fin m) : F (f p) = if p.2 ∉ C then g (m-1) else 0 := by
      have hp : (∀ c ∈ C, permits f (f p) c) ↔ p.2 ∉ C := by
        refine ⟨fun h hc ↦ h _ hc p rfl rfl,?_⟩
        intro hn c hc q hq
        obtain rfl := f.injective hq
        exact fun e ↦ hn (e ▸ hc)
      unfold F
      rw [mask_eq,size,allowed_card,ite_eq_left (show f p ∈ Set.range f from ⟨p,rfl⟩)]
      change (if ∀ c ∈ C, permits f (f p) c then (1:ℂ) else 0) * _ = _
      simp only [hp,ite_mul,one_mul,zero_mul]
    rw [show S = univ.image f from rfl,sum_image f.injective.injOn]
    simp_rw [he]
    rw [Fintype.sum_prod_type]
    have ha : ∑ c : Fin m, (if c ∉ C then g (m-1) else 0) =
        ↑(m-C.card) * g (m-1) := by
      rw [← sum_filter,show univ.filter (fun c ↦ c ∉ C) = Cᶜ by ext; simp,
        sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin]
    simp only [ha,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_assoc,← Nat.cast_mul]

end
end
end Sudoku.Rect
