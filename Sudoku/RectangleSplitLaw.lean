module

public import Sudoku.RectanglePeak
public import Sudoku.ProductPerturbation
import Mathlib.Tactic.Ring

/-! # Splitting product averages into ordinary and repeated coordinates -/

namespace Sudoku.Rect
@[expose] public section
open Finset Mesh AnalyticWeights
open scoped Classical
noncomputable section
variable {m k h q : ℕ} {ζ : ℂ}

def combine {I : Type} (v : Fin m → I) (z : Ordinary m k → I) (e : Index m k) :=
  match e.1 with
  | none => v e.2
  | some i => z (i,e.2)

def splitSample (m k q : ℕ) :
    ((Fin m → Fin q) × (Ordinary m k → Fin q)) ≃ (Index m k → Fin q) where
  toFun t := combine t.1 t.2
  invFun t := (fun j ↦ t (none,j), fun e ↦ t (some e.1,e.2))
  left_inv _ := rfl
  right_inv t := by funext e; rcases e with ⟨_|i,j⟩ <;> rfl

def nested (k : ℕ) (x p d : Fin q → ℂ) (G : Array m k → ℂ) :=
  partialAvg x d univ (fun v ↦ partialAvg x p univ (fun z ↦ G (combine v z)) 1) 1

theorem split_product (x p d : Fin q → ℂ) (G : Array m k → ℂ) :
    productMean (combine (fun _ ↦ d) (fun _ ↦ p))
      (fun t ↦ G (x ∘ t)) = nested k x p d G := by
  unfold productMean nested partialAvg
  rw [← Equiv.sum_comp (splitSample m k q),Fintype.sum_prod_type]
  refine sum_congr (by ext; simp) ?_
  intro v _
  rw [mul_sum]
  refine sum_congr (by ext; simp) ?_
  intro z _
  have he : x ∘ splitSample m k q (v,z) =
      combine (fixCells x univ v 1) (fixCells x univ z 1) := by
    funext e; rcases e with ⟨_|i,j⟩ <;> simp [combine,fixCells] <;> rfl
  dsimp only
  rw [he,← mul_assoc]
  congr 1
  rw [show splitSample m k q (v,z) = combine v z from rfl]
  simp [combine,Fintype.prod_prod_type,Fintype.prod_option]

def nearProduct (ζ : ℂ) (h : ℕ) (e : Index m k) (i : Fin q) :=
  combine (fun _ ↦ trimLaw ζ (rowMean m k h) (rowRadius m k))
    (fun _ ↦ nearLaw ζ m) e i

def fullProduct (ζ : ℂ) (h : ℕ) (e : Index m k) (i : Fin q) :=
  Mesh.cellWeight ζ (target m k h e) i

theorem near_nested (ζ : ℂ) (q h : ℕ) (G : Array m k → ℂ) :
    productMean (nearProduct (q := q) ζ h) (fun t ↦ G (phase ζ t)) =
      nested k (meshPoint (q := q) ζ) (nearLaw ζ m)
        (trimLaw ζ (rowMean m k h) (rowRadius m k)) G :=
  split_product (meshPoint (q := q) ζ) (nearLaw ζ m)
    (trimLaw ζ (rowMean m k h) (rowRadius m k)) G

theorem full_product (ζ : ℂ) (q h : ℕ) (G : Array m k → ℂ) :
    productMean (fullProduct (q := q) ζ h) (fun t ↦ G (phase ζ t)) = poisson ζ q h G := by
  unfold productMean poisson mass
  rw [sum_div]
  apply sum_congr rfl
  intro t _
  simp only [fullProduct,Mesh.cellWeight,meshPoint,phase,prod_div_distrib,prod_const,card_univ]
  ring

theorem combine_eq (v : Fin m → ℂ) (z : Ordinary m k → ℂ) :
    combine v z = slice 1 (expandRow 1 v) z := by
  funext e; rcases e with ⟨_|i,j⟩ <;> simp [combine,slice,expandRow]

theorem near_product (k : ℕ) (f : Placement m h) (ζ : ℂ) :
    productMean (nearProduct (m := m) (k := k) (q := m^6) ζ h)
      (fun t ↦ ratio f (phase ζ t)) = peak k f ζ 1 := by
  rw [near_nested]
  unfold nested peak joint rowIntegrand ordinaryAvg ordinary
  simp_rw [combine_eq]

end
end
end Sudoku.Rect
