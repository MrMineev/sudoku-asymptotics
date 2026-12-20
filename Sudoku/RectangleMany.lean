module

public import Sudoku.RectangleLinks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Arbitrary multiplicity on the sparse disc -/

namespace Sudoku.Rect.Stack
@[expose] public section
open Finset Network Real Mesh
open scoped Classical
noncomputable section
variable {m k h : ℕ} {f : Placement m h} {s : Symbol m} {z : Array m k}
  {a : Line m k → ℂ} {L : ℝ}

def alphabet (f : Placement m h) (s : Symbol m) : Fin (Rect.size f s) ↪ Fin m :=
  (number f s).toEmbedding.trans (Function.Embedding.subtype _)

theorem alphabet_range (f : Placement m h) (s : Symbol m) (y : Fin m) :
    y ∈ Set.range (alphabet f s) ↔ permits f s y := by
  constructor
  · rintro ⟨r,rfl⟩
    exact (number f s r).property
  intro hy
  exact ⟨(number f s).symm ⟨y,hy⟩,by simp [alphabet]⟩

def manyWeight (hk : k ≤ m) (z : Array m k) :=
  letterWeight 1 1024 (unfoldRows (Fin.castLEEmb hk) z)

def manyCost := 1024 * Plan.constant 1024

theorem many_floor (hk : k ≤ m) (z : Array m k) (d : ℕ) (y : Fin m) :
    √(d / ((m:ℝ)/1024)) ≤ manyWeight hk z d y := by
  unfold manyWeight letterWeight Plan.variation
  exact le_add_of_nonneg_right (by positivity)

theorem many_budget (hm : 0 < m) (hk : k ≤ m) (hg : 10^16 ≤ growth m)
    (hz : Disc (64*radius m) (cutoff m) z) (d : ℕ) :
    (d:ℝ) + ∑ y, (manyWeight hk z d y)^2 ≤ 10^18 * (d + growth m^2) := by
  let e := Fin.castLEEmb hk
  have ht := weight_squares hm (by norm_num : (0:ℝ) < 1024) 1 (unfoldRows e z) d
  unfold letterBudget at ht
  unfold manyWeight
  linarith [unfolded_deviation hg hz e,Nat.cast_nonneg (α := ℝ) d,sq_nonneg (growth m)]

theorem many_variation (hm : 0 < m) (hk : k ≤ m)
    (ha : ∀ l, a l ≠ 0) (hu : ∀ l, ‖a l‖ ≤ 5/4)
    (hc : Centred (gauge a z) L) (hl : L ≤ 7) (b : Fin k ↪ Allowed f s)
    (d : ℕ) (r : Fin (Rect.size f s)) :
    Plan.variation (permMatrix (gauge a z ∘ view b)) r ≤
      1024*((m:ℝ)/1024)^2 * manyWeight hk z d (alphabet f s r) := by
  let e := Fin.castLEEmb hk
  apply ((variation_view b e _ r).trans (variation_gauge e ha hu hc hl _)).trans
  let V := Plan.variation (permMatrix (unfoldRows e z)) (alphabet f s r)
  have hv : 0 ≤ V := by unfold V Plan.variation; positivity
  change 18*V ≤ 1024*((m:ℝ)/1024)^2 *
    (√(d / ((m:ℝ)/1024)) + (2/1 + 1024^2)*(V/(m:ℝ)^2))
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (sqrt_nonneg _)) (by positivity))
  field_simp
  linarith

theorem many_margin {d : ℕ} (hd : 0 < d) (hd' : (d:ℝ) ≤ m / (1024:ℝ))
    (hm : 2 ≤ m) (hc : Centred z L) (hL : 0 ≤ L) (hl : L ≤ 7)
    (b : Fin k ↪ Allowed f s) (i : Fin k) (u : Fin m) (hp : permits f s u)
    {g : ℝ} (hg : √(d / ((m:ℝ)/1024)) ≤ g) :
    (m:ℝ)/1024 * ‖∑ r, ink f s z i u r‖ + 2*d ≤ 1024*(m/1024:ℝ)*g := by
  have ht := ink_signed hm hc hL hl b i u
  rw [penalty,ite_eq_left hp] at ht
  have hw : 0 < (m:ℝ)/1024 := by positivity
  have hh : √(d / ((m:ℝ)/1024)) ≤ 1 := by
    rw [sqrt_le_iff]; exact ⟨by norm_num,by rw [one_pow,div_le_iff₀ hw,one_mul]; exact hd'⟩
  have hs := (pow_le_of_le_one (sqrt_nonneg _) hh (by decide : (2:ℕ) ≠ 0)).trans hg
  rw [sq_sqrt (by positivity),div_le_iff₀ hw] at hs
  linarith [show (1:ℝ) ≤ d by exact_mod_cast hd]

theorem many_ratio (hm : 2 ≤ m) (hk : k ≤ m)
    (ha : ∀ l, a l ≠ 0) (hu : ∀ l, ‖a l‖ ≤ 5/4)
    (hc : Centred (gauge a z) L) (hL : 0 ≤ L) (hl : L ≤ 7)
    (b : Fin k ↪ Allowed f s) (p : Marks m k) (u : Network.Labels m)
    (hi : 0 < (Network.active (pad hk p) s).card) :
    ‖markRatio f z (common (gauge a z)) p (front hk u) s‖ ≤
      (manyCost / m)^(Network.active (pad hk p) s).card *
        soloProduct (restricted (alphabet f s)
          (manyWeight hk z (Network.active (pad hk p) s).card))
          (Network.active (pad hk p) s) (requests u s) := by
  let I := Network.active (pad hk p) s
  let v := requests u s
  let w := (m:ℝ)/1024
  let W := manyWeight hk z I.card
  let A := permMatrix (gauge a z ∘ view b)
  let B := markedView b (gauge a z) (common (gauge a z)) p (front hk u)
  have hn := size_lower hm f s
  have hn' : 0 < Rect.size f s := by omega
  have hw : 0 < w := by unfold w; positivity
  let col := Function.extend (slotMap hk) (indexOf b) (fun _ ↦ (⟨0,hn'⟩ : Fin (Rect.size f s)))
  let back := Function.extend (indexOf b) (slotMap hk) (fun _ ↦ (⟨0,by omega⟩ : Fin m))
  have hx : Function.Injective (indexOf b) := fun _ _ e ↦
    b.injective ((number f s).symm.injective e)
  have hcol (i) : col (slotMap hk i) = indexOf b i :=
    (slotMap hk).injective.extend_apply _ _ _
  have hback : ∀ j ∈ I, back (col j) = j := by
    intro j hj
    obtain ⟨i,rfl⟩ := active_range hk p s hj
    rw [hcol]
    exact hx.extend_apply _ _ _
  have hB (i) (hi : s ∈ p i) (r) :
      B r (col (slotMap hk i)) = ink f s (gauge a z) i (v (slotMap hk i)) r := by
    rw [hcol]
    exact view_ink b _ _ _ i hi r
  have hb : Replaces A B (I.image col) 1024 := by
    constructor
    · intro j hj i
      symm
      apply view_plain
      exact fun l h e ↦ hj (mem_image.mpr
        ⟨_,(active_left hk p s l).mpr h,(hcol l).trans e.symm⟩)
    intro j hj
    obtain ⟨l,hm',rfl⟩ := mem_image.mp hj
    obtain ⟨i,rfl⟩ := active_range hk p s hm'
    simp only [hB i ((active_left hk p s i).mp hm')]
    exact (ink_mass hc hl _ _).trans (by norm_num)
  have hsize : (Rect.size f s:ℝ) ≤ m := by
    exact_mod_cast (show Rect.size f s ≤ m by rw [Rect.size,allowed_card]; split <;> omega)
  have hp : ‖B.permanent‖ ≤ Sudoku.envelope w A * (Plan.constant 1024 / w)^I.card *
      soloProduct (restricted (alphabet f s) W) I v := by
    apply links_bound hback hw (by unfold w; linarith) hi (many_floor hk z I.card)
      (fun i j ↦ (entry_eight hc hl _).trans (by norm_num)) hb
    · intro j hj r hr
      obtain ⟨i,rfl⟩ := active_range hk p s hj
      rw [hB i ((active_left hk p s i).mp hj)]
      apply (mul_le_mul_of_nonneg_left (ink_bound hc hl _ _ _) hw.le).trans
      change (number f s r).val ≠ v (slotMap hk i) at hr
      rw [ite_eq_right hr,zero_add]
      unfold w
      field_simp
      norm_num
    · intro hf j hj r hr
      obtain ⟨i,rfl⟩ := active_range hk p s hj
      simp only [hB i ((active_left hk p s i).mp hj)]
      exact many_margin hi hf hm hc hL hl b _ _
        ((alphabet_range f s _).mp ⟨r,hr⟩) (many_floor hk z I.card _)
    intro j _ r hr
    rw [← hr]
    exact many_variation (by omega) hk ha hu hc hl b _ r
  rw [← mark_gauge b a ha,markRatio,factor_view b,factor_view b,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  change ‖B.permanent / A.permanent‖ ≤ (manyCost / m)^I.card *
    soloProduct (restricted (alphabet f s) W) I v
  have hw' : 0 < (Rect.size f s:ℝ)/128 := by positivity
  have hlow : (m:ℝ) ≤ 2*Rect.size f s := by exact_mod_cast hn
  have ht : Sudoku.envelope w A ≤ ‖A.permanent‖ :=
    (envelope_mono hw.le (by unfold w; linarith : w ≤ (Rect.size f s:ℝ)/128) A).trans_eq
      ((hc.view_mild hm hL b).budget.attain hw' (by ring))
  have hs : 0 ≤ soloProduct (restricted (alphabet f s) W) I v := by
    apply solo_nonneg
    intro y
    unfold restricted
    split
    · exact (sqrt_nonneg _).trans (many_floor hk z I.card _)
    norm_num
  rw [show manyCost / m = Plan.constant 1024 / w by unfold manyCost w; ring]
  have hpos : 0 < Plan.constant 1024 := by norm_num [Plan.constant]
  by_cases he : A.permanent = 0
  · rw [he,div_zero,norm_zero]; positivity
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr he),mul_comm _ ‖_‖,← mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) hs)

end
end
end Sudoku.Rect.Stack
