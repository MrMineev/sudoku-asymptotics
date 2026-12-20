module

public import Sudoku.DiscEnergy

/-! # Relabelling and exact one-position cancellation in a row -/

namespace Sudoku.Network.Disc
@[expose] public section
open Finset Letters Function Equiv Matrix
open SymbolAction (Positions letters marked act fixing)
open scoped Classical BigOperators
noncomputable section
variable {m : ℕ} {S : Positions m} {s : Symbol m} {d : Fin m}

theorem raw_letters (π : Perm (Fin m)) (S : Positions m) (x y : X m) :
    rawGram S (letters π x) y = rawGram S x y := by
  have he : component S (letters π x) = component S x := by
    unfold component
    congr 1
    funext w
    rw [polar_symm false (letters π x), (polar_feature m false).letters w π x, polar_symm]
  simp only [rawGram,he]

def paint (S : Positions m) (π : Perm (Fin m)) (u : Word m) : Word m :=
  fun r ↦ if r ∈ S then π (u r) else u r

theorem paint_trim (π : Perm (Fin m)) (S : Positions m) (d : Fin m) (x : X m) :
    trim d S (letters π x) = paint S π (trim d S x) := by
  funext r
  by_cases hr : r ∈ S <;> simp [trim,paint,hr,letters]

theorem paint_inverse (S : Positions m) (π : Perm (Fin m)) (u : Word m) :
    paint S π.symm (paint S π u) = u := by
  funext r
  by_cases hr : r ∈ S <;> simp [paint,hr]

theorem paint_inputs (π : Perm (Fin m)) (S : Positions m) (d : Fin m) (u : Word m) :
    (inputs d S (paint S π u)).card = (inputs d S u).card := by
  symm
  have hb : Bijective (letters π) :=
    ⟨LeftInverse.injective (g := letters π.symm)
      (fun x ↦ Subtype.ext (funext fun _ ↦ π.symm_apply_apply _)),
      fun x ↦ ⟨letters π.symm x,Subtype.ext (funext fun _ ↦ π.apply_symm_apply _)⟩⟩
  apply card_bijective _ hb
  intro x
  have hi : Injective (paint S π) := LeftInverse.injective (paint_inverse S π)
  simp [inputs,paint_trim,hi.eq_iff]

theorem grouped_paint (π : Perm (Fin m)) (S : Positions m) (d : Fin m) (u v : Word m) :
    grouped d S (paint S π u) v = grouped d S u v := by
  rcases (inputs d S u).eq_empty_or_nonempty with hu | ⟨x,hx⟩
  · have he : inputs d S (paint S π u) = ∅ := card_eq_zero.mp (by rw [paint_inputs,hu,card_empty])
    simp [grouped,he,hu]
  rcases (inputs d S v).eq_empty_or_nonempty with hv | ⟨y,hy⟩
  · simp [grouped,hv]
  rw [← (mem_filter.mp hx).2,← (mem_filter.mp hy).2,← paint_trim,grouped_trim,
    grouped_trim,raw_letters]

theorem leg_paint (π : Perm (Fin m)) (S : Positions m) (d : Fin m) (u : Word m) :
    leg d S (paint S π u) = leg d S u := by simp only [leg,grouped_paint]

theorem raw_zero (hs : s ∉ S) (d : Fin m) (u : Word m) (y : X m) :
    ∑ x ∈ inputs d S u, rawGram (insert s S) x y = 0 := by
  let v : X m → ℝ := fun x ↦ if trim d S x = u then 1 else 0
  have he : marked (insert s S) *ᵥ v = 0 := by
    rw [marked,← mulVec_mulVec,SymbolAction.layer_annihilates
      (card_lt_card (ssubset_insert hs)) (SymbolAction.positions_le _),mulVec_zero]
    intro σ hσ x
    have ht : trim d S (act σ x) = trim d S x := by
      funext r
      by_cases hr : r ∈ S
      · simp only [trim,ite_eq_left hr]
        exact congrArg x.val (SymbolAction.mem_fixing.mp hσ r hr)
      simp [trim,hr]
    simp only [v,ht]
  have hc := congrArg (fun w ↦ rootMatrix m *ᵥ w) he
  simp only [component_matrix,mulVec_zero] at hc
  have hv (j) : ∑ x ∈ inputs d S u, component (insert s S) x j = 0 := by
    simpa [v,inputs,Finset.sum_apply,ite_apply,sum_filter] using congrFun hc j
  unfold rawGram
  rw [← expect_sum_comm]
  apply expect_eq_zero
  intro j _
  rw [← sum_mul,hv,zero_mul]

theorem inputs_partition (hs : s ∉ S) {u : Word m} (hu : u s = d) (a : Fin m) :
    inputs d (insert s S) (update u s a) = (inputs d S u).filter fun x ↦ x.val s = a := by
  ext x
  simp only [inputs,mem_filter,mem_univ,true_and,funext_iff]
  constructor
  · intro h
    refine ⟨?_,by simpa [trim] using h s⟩
    intro r
    by_cases hr : r = s
    · simp [hr,trim,hs,hu]
    simpa [trim,hr] using h r
  rintro ⟨h,ha⟩ r
  by_cases hr : r = s
  · simp [hr,trim,ha]
  simpa [trim,hr] using h r

theorem raw_partition (hs : s ∉ S) {u : Word m} (hu : u s = d) (y : X m) :
    ∑ a, ∑ x ∈ inputs d (insert s S) (update u s a), rawGram (insert s S) x y = 0 := by
  simp_rw [inputs_partition hs hu]
  rw [sum_fiberwise,raw_zero hs]

theorem inputs_size (hs : s ∉ S) {u : Word m} (hu : u s = d) (a : Fin m) :
    (inputs d S u).card * (m - (S.filter fun t ↦ u t = a).card) =
      (m^2 - S.card) * (inputs d (insert s S) (update u s a)).card := by
  have hn : (Sᶜ : Positions m).card = m^2 - S.card := by simp [card_compl,Symbol]
  have he (j) (hj : j ∈ Sᶜ) : ((inputs d S u).filter fun x ↦ x.val j = a).card =
      (inputs d (insert s S) (update u s a)).card := by
    rw [inputs_partition hs hu]
    apply card_bijective _ (act (swap s j)).bijective
    intro x
    have ht : trim d S (act (swap s j) x) = trim d S x := by
      funext r
      by_cases hr : r ∈ S
      · simp only [trim,ite_eq_left hr]
        change x.val (swap s j r) = _
        rw [swap_apply_of_ne_of_ne (show r ≠ s from fun h ↦ hs (h ▸ hr))
          (show r ≠ j from fun h ↦ mem_compl.mp hj (h ▸ hr))]
      simp [trim,hr]
    have hv : (act (swap s j) x).val s = x.val j := congrArg x.val (swap_apply_left ..)
    simp [inputs,ht,hv]
  have hw (x) (hx : x ∈ inputs d S u) :
      (Sᶜ.filter fun j ↦ x.val j = a).card = m - (S.filter fun t ↦ u t = a).card := by
    rw [occ_free x (show x ∈ copies S x by simp [copies]),← (mem_filter.mp hx).2]
    congr 1
    exact congrArg card (filter_congr fun i hi ↦ by simp [trim,hi])
  rw [← hn,← smul_eq_mul,← sum_const,← smul_eq_mul,← sum_const,
    ← sum_congr rfl hw,← sum_congr rfl he]
  simp only [card_filter]
  rw [sum_comm]

end
end
end Sudoku.Network.Disc
