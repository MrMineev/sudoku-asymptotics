module

public import Sudoku.LetterTensor

/-! # Squared letter contractions for a fixed mask -/

namespace Sudoku.Network.Letters
@[expose] public section
open Finset Real Equiv
open scoped Classical
noncomputable section
variable {m : ℕ} {d : Fin m} {p : Mask m}

abbrev Words (m : ℕ) := Fin m → Word m
abbrev Form (m : ℕ) := Fin m → Word m → Word m → ℝ

def Pinned (d : Fin m) (p : Mask m) (L : Form m) :=
  ∀ i u v, L i u v ≠ 0 → ∀ s ∉ p i, u s = d ∧ v s = d

def hs (L : Form m) (i : Fin m) := √(∑ u, ∑ v, L i u v ^ 2)

def factors (p : Mask m) (f : Symbol m → Fin m → ℝ) (u : Words m) :=
  ∏ s, soloProduct (f s) (active p s) (fun i ↦ u i s)

abbrev Double (m : ℕ) := Symbol m ⊕ Symbol m

def liftForm (L : Form m) : Rows (Double m) m :=
  fun i w ↦ L i (fun s ↦ w (.inl s)) (fun s ↦ w (.inr s))

def index (s : Double m) : Symbol m := Sum.elim id id s

theorem lift_supported {L : Form m} (hp : Pinned d p L) :
    Supported d (fun t ↦ active p (index t)) univ (liftForm L) := by
  intro t _ i hi w hw
  simp only [active,mem_filter,mem_univ,true_and] at hi
  by_contra hn
  have h := hp i (fun s ↦ w (.inl s)) (fun s ↦ w (.inr s)) hn (index t) hi
  cases t with
  | inl s => exact hw h.1
  | inr s => exact hw h.2

theorem lift_hs (L : Form m) (i : Fin m) :
    √(∑ w, liftForm L i w ^ 2) = hs L i := by
  rw [hs,← Fintype.sum_prod_type' (fun u v ↦ L i u v ^ 2)]
  exact congrArg Real.sqrt ((sumArrowEquivProdArrow (Symbol m) (Symbol m) (Fin m)).sum_comp
    (fun x ↦ L i x.1 x.2 ^ 2))

def replicas (m : ℕ) : Grid (Double m) m ≃ Words m × Words m :=
  (sumArrowEquivProdArrow _ _ _).trans
    (prodCongr (piComm fun _ _ ↦ Fin m) (piComm fun _ _ ↦ Fin m))

theorem two_copies {f : Symbol m → Fin m → ℝ} {B : Symbol m → ℝ} {L : Form m}
    (hf : ∀ s y, 0 ≤ f s y) (hL : ∀ i u v, 0 ≤ L i u v) (hp : Pinned d p L)
    (hb : ∀ s, ((active p s).card : ℝ) + ∑ y, (f s y)^2 ≤ B s) :
    ∑ u, ∑ v, factors p f u * factors p f v * (∏ i, L i (u i) (v i)) ≤
      (∏ s, (4 * B s)^(active p s).card) * ∏ i, hs L i := by
  have h := tensor (R := liftForm L) (fun t ↦ hf (index t)) (fun i _ ↦ hL i _ _) (lift_supported hp)
    (B := fun t ↦ B (index t)) (fun t ↦ hb (index t))
  simp_rw [lift_hs,Fintype.prod_sum_type] at h
  change _ ≤ ((∏ s, (2 * √(B s))^(active p s).card) *
    (∏ s, (2 * √(B s))^(active p s).card)) * _ at h
  have he (s : Symbol m) : (2 * √(B s))^(active p s).card *
      (2 * √(B s))^(active p s).card = (4 * B s)^(active p s).card := by
    have hn : 0 ≤ B s := le_trans (by positivity) (hb s)
    rw [← mul_pow,← sq,mul_pow,Real.sq_sqrt hn]
    norm_num
  rw [← prod_mul_distrib] at h
  simp_rw [he] at h
  apply le_trans _ h
  rw [← Fintype.sum_prod_type',← (replicas m).sum_comp]
  exact le_rfl

end
end
end Sudoku.Network.Letters
