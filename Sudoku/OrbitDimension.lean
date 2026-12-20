module

public import Sudoku.SparseOrbit
import Mathlib.Data.Sym.Card

/-! # Counting monomials of the tensor action on sparse words

Record the two contingency tables as multisets padded by a dummy symbol.
The exceptional table has only `s` entries, even though it uses all m² cells.
-/

namespace Sudoku.Compression
@[expose] public section
open Finset Matrix Module
open scoped Classical
noncomputable section
variable {m r s : ℕ} {J : Type}

def padded (S : Finset (Symbol m)) (h : S.card ≤ s) (f : S → J) : Sym (Option J) s :=
  Sym.mk (S.attach.val.map (some ∘ f) + Multiset.replicate (s-S.card) none) (by
    simp only [Multiset.card_add,Multiset.card_map,Multiset.card_replicate,
      ← Finset.card_def,card_attach,Nat.add_sub_of_le h])

def weight (g : J → ℂ) (t : Sym (Option J) s) :=
  (t.val.map (fun a ↦ (a.map g).getD 1)).prod

theorem weight_padded (S : Finset (Symbol m)) (h : S.card ≤ s) (f : S → J) (g : J → ℂ) :
    weight g (padded S h f) = ∏ i ∈ S.attach, g (f i) := by
  simp [weight,padded,Multiset.map_add,Multiset.prod_add,Multiset.map_map,
    Multiset.map_replicate,Multiset.prod_replicate,prod_eq_multiset_prod,Function.comp_def]

abbrev Tables (m r s : ℕ) :=
  Sym (Option (Fin m × Fin r)) (m^2) × Sym (Option (Fin m × Fin m)) s

def tables (x y : Word m) (hy : Sparse r s y) : Tables m r s :=
  (padded (univ.filter fun i ↦ ¬r ≤ (y i).val)
    (by simpa [Symbol] using card_le_univ (univ.filter fun i ↦ ¬r ≤ (y i).val))
    (fun i ↦ (x i,⟨(y i).val,lt_of_not_ge (mem_filter.mp i.property).2⟩)),
   padded (univ.filter fun i ↦ r ≤ (y i).val) hy (fun i ↦ (x i,y i)))

def readTables (hr : r ≤ m) (A : LetterMap m) (t : Tables m r s) :=
  weight (fun e ↦ A e.1 (e.2.castLE hr)) t.1 * weight (fun e ↦ A e.1 e.2) t.2

theorem read_tables (hr : r ≤ m) (A : LetterMap m) (x y : Word m) (hy : Sparse r s y) :
    readTables hr A (tables x y hy) = tensor A x y := by
  simp only [readTables,tables,weight_padded]
  rw [mul_comm,weight_padded (s := s) _ hy]
  change (∏ i ∈ (univ.filter fun i ↦ r ≤ (y i).val).attach, A (x i.val) (y i.val)) *
    (∏ i ∈ (univ.filter fun i ↦ ¬r ≤ (y i).val).attach, A (x i.val) (y i.val)) = _
  rw [prod_attach _ (fun i ↦ A (x i) (y i)),prod_attach _ (fun i ↦ A (x i) (y i))]
  exact prod_filter_mul_prod_filter_not _ _ _

def lookup (m r s : ℕ) : (Tables m r s → ℂ) →ₗ[ℂ] WordMap m where
  toFun f := .of fun x y ↦ if hy : Sparse r s y then f (tables x y hy) else 0
  map_add' f g := by ext x y; by_cases h : Sparse r s y <;> simp [h]
  map_smul' a f := by ext x y; by_cases h : Sparse r s y <;> simp [h]

def restricted (r s : ℕ) (A : LetterMap m) : WordMap m :=
  .of fun x y ↦ if Sparse r s y then tensor A x y else 0

def channels (m r s : ℕ) :=
  Submodule.span ℂ (Set.range (restricted (m := m) r s))

def cost (m r s : ℕ) :=
  (m*r + m^2).choose (m*r) * (m^2 + s).choose s

theorem table_count (m r s : ℕ) : Fintype.card (Tables m r s) = cost m r s := by
  simp only [Tables,Fintype.card_prod,Sym.card_sym_eq_choose,Fintype.card_option,
    Fintype.card_fin,cost,← sq]
  rw [show m*r+1+m^2-1 = m*r+m^2 by omega,show m^2+1+s-1 = m^2+s by omega,
    ← Nat.choose_symm_add]

theorem channel_dimension (hr : r ≤ m) (s : ℕ) :
    finrank ℂ (channels m r s) ≤ cost m r s := by
  have he : channels m r s ≤ LinearMap.range (lookup m r s) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A,rfl⟩
    refine ⟨readTables hr A,?_⟩
    ext x y
    by_cases hy : Sparse r s y <;> simp [lookup,restricted,hy,read_tables]
  apply (Submodule.finrank_mono he).trans
  simpa only [finrank_pi,table_count] using (lookup m r s).finrank_range_le

end
end
end Sudoku.Compression
