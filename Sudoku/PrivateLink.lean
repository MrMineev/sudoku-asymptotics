module

public import Sudoku.LegBound
public import Sudoku.DiscSummation

/-! # Eliminate a private pair before contracting the other symbols of a row -/

namespace Sudoku.Network.Disc
@[expose] public section
open Finset Letters Function Real
open SymbolAction (Positions)
open scoped Classical
noncomputable section
variable {m : ℕ} {i j : Fin m} {z : Cell m → ℂ} {p : Mask m}
  {S : Positions m} {s : Symbol m} {d : Fin m}

def rest (i j : Fin m) := (univ.erase i).erase j

theorem prod_pair (h : i ≠ j) (f : Fin m → ℝ) :
    ∏ k, f k = f i * f j * ∏ k ∈ rest i j, f k := by
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ j⟩),mul_assoc,rest]

theorem pair_total (h : i ≠ j) (R : Table m) (hr : ∀ k y, 0 ≤ R k y) :
    total {i,j} (prize z 2) R ≤
      (∑ a, R i a * spread (R j) a) * ∏ k ∈ rest i j, ∑ y, R k y := by
  let Q := fun a b : Fin m ↦ (if b = a then (1:ℝ) else 0) + 1 / m
  have hq (v : Fin m → Fin m) : soloProduct (prize z 2) {i,j} v ≤ Q (v i) (v j) := by
    by_cases he : v j = v i
    · rw [solo_pair (notMem_singleton.mpr h) (mem_singleton_self _) he]
      simp [soloProduct,solos,Q,he]
    rw [solo_insert (notMem_singleton.mpr h) (by simpa using he)]
    have hs : solos {j} v = {j} := by ext; simp [solos]; grind
    rw [soloProduct,hs,prod_singleton]
    simp only [Q,he,ite_false,zero_add,prize,ite_true,← sq,div_pow,sq_sqrt (Nat.cast_nonneg _)]
    norm_num
  let A := fun a k ↦ if k = i then Letters.scale R i (pin a) k else Letters.scale R j (Q a) k
  have he (v : Fin m → Fin m) : Q (v i) (v j) * value R v = ∑ a, value (A a) v := by
    have hv (a) : A a = Letters.scale (Letters.scale R j (Q a)) i (pin a) := by
      funext k
      by_cases hk : k = i <;> simp [A,Letters.scale,hk,h]
    simp only [hv,scale_value,pin,ite_mul,one_mul,zero_mul]
    simp [eq_comm]
  apply (sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hq v)
    (show 0 ≤ value R v from prod_nonneg fun k _ ↦ hr k _)).trans
  simp_rw [he]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro a _
  change ∑ v : Fin m → Fin m, ∏ k, A a k (v k) ≤ _
  rw [← Fintype.prod_sum,prod_pair h]
  have hi : ∑ y, A a i y = R i a := by simp [A,Letters.scale,pin,ite_mul]
  have hj : ∑ y, A a j y = spread (R j) a := by
    simp [A,Letters.scale,h.symm,Q,add_mul,ite_mul,sum_add_distrib,← mul_sum,spread,div_eq_mul_inv]
    ring
  rw [hi,hj]
  apply le_of_eq
  congr 1
  apply prod_congr rfl
  intro k hk
  obtain ⟨hj',hk⟩ := mem_erase.mp hk
  simp [A,Letters.scale,hj',(mem_erase.mp hk).1]

abbrev Sheet (m : ℕ) := Letters.Rows (Symbol m) m
abbrev Plane (m : ℕ) := Grid (Symbol m) m

def thread (d : Fin m) (s : Symbol m) (R : Row (Symbol m) m) (a : Fin m) :=
  R (update (fun _ ↦ d) s a)

def joinRow (d : Fin m) (s : Symbol m) (S : Positions m) (R : Row (Symbol m) m)
    (u : Word m) := ∑ a, strip d s S u a * spread (thread d s R) a

def point (d : Fin m) (u : Word m) : ℝ := if u = fun _ ↦ d then 1 else 0

def splice (d : Fin m) (s : Symbol m) (S : Positions m) (R : Sheet m) (i j k : Fin m) :=
  if k = i then joinRow d s S (R j) else if k = j then point d else reduce s (R k)

theorem splice_nn {R : Sheet m} (hr : ∀ k u, 0 ≤ R k u) (k : Fin m) (w : Word m) :
    0 ≤ splice d s S R i j k w := by
  unfold splice
  split_ifs
  · exact sum_nonneg fun a _ ↦ mul_nonneg (sqrt_nonneg _) (add_nonneg (hr j _)
      (div_nonneg (sum_nonneg fun _ _ ↦ hr j _) (Nat.cast_nonneg _)))
  · unfold point; split <;> norm_num
  exact sqrt_nonneg _

theorem splice_support {R : Sheet m} (hs : s ∉ S) (hi : p i = insert s S)
    (hp : Supported d (active p) (insert s S) R) :
    Supported d (active p) S (splice d s S R i j) := by
  intro t ht k hk w hw
  have hn : k ≠ i := by
    rintro rfl
    exact hk (Parallel.incidence.mpr (by rw [hi]; exact mem_insert_of_mem ht))
  simp only [splice,ite_eq_right hn]
  split
  · unfold point
    exact ite_eq_right fun e ↦ hw (congrFun e t)
  exact reduce_support hs hp t ht k hk w hw

theorem splice_value {R : Sheet m} (hs : s ∉ S) (h : i ≠ j)
    (he : active p s = {i,j}) (hj : ∀ r ∈ S, r ∉ p j)
    (hi : R i = leg d (insert s S)) (hr : ∀ k u, 0 ≤ R k u)
    (hp : Supported d (active p) (insert s S) R)
    {v : Plane m} (hv : v ∈ cube (fun _ ↦ d) S) :
    total (active p s) (tickets z p s) (Letters.slice R v s) ≤
      rowsValue (splice d s S R i j) v := by
  let w := fun k t ↦ v t k
  let A := Letters.slice R v s
  have hn (k y) : 0 ≤ A k y := hr _ _
  rw [tickets,he,card_pair h]
  apply (pair_total h A hn).trans
  rw [rowsValue,prod_pair h]
  have ho (k) (hk : k ∈ rest i j) : ∑ y, A k y = splice d s S R i j k (w k) := by
    obtain ⟨hj',hk⟩ := mem_erase.mp hk
    have hi' := (mem_erase.mp hk).1
    have hx : k ∉ active p s := by simp [he,hi',hj']
    have ht := rate_size d (active p s) A k (hn k) (fun ha y hy ↦
      hp _ (mem_insert_self ..) k ha _ (by simpa using hy))
    simp only [Letters.rate,ite_eq_right hx] at ht
    simp only [splice,ite_eq_right hi',ite_eq_right hj']
    exact ht
  rw [prod_congr rfl ho]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun k _ ↦ splice_nn hr k _)
  simp only [splice,ite_true,ite_eq_right h.symm]
  by_cases hw : w j = fun _ ↦ d
  · have ha : A j = thread d s (R j) := by
      funext a
      change R j (update (w j) s a) = _
      rw [hw]; rfl
    change _ ≤ joinRow d s S (R j) (w i) * point d (w j)
    rw [point,ite_eq_left hw,mul_one,ha]
    exact le_of_eq (sum_congr rfl fun a _ ↦ by simp [A,Letters.slice,hi,strip,w])
  have hz (y) : A j y = 0 := by
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hw
    have ht' : t ∈ S := by
      by_contra he'
      exact ht (congrFun (mem_cube.mp hv t he') j)
    have ht'' : t ≠ s := fun e ↦ hs (e ▸ ht')
    apply hp t (mem_insert_of_mem ht') j (fun e ↦ hj t ht' (Parallel.incidence.mp e))
    change update (w j) s y t ≠ d
    rwa [update_of_ne ht'']
  change _ ≤ joinRow d s S (R j) (w i) * point d (w j)
  simp [spread,hz,point,hw]

theorem thread_size (hs : s ∉ S) (R : Row (Symbol m) m) (d : Fin m) :
    size (thread d s R) ≤ rowSize d (insert s S) R := by
  rw [rowSize,cube_sum hs]
  apply sqrt_le_sqrt
  exact single_le_sum (f := fun u ↦ ∑ a, R (update u s a) ^ 2)
    (fun _ _ ↦ by positivity) (mem_cube.mpr (fun _ _ ↦ rfl) :
      (fun _ ↦ d) ∈ cube d S)

theorem point_size (S : Positions m) (d : Fin m) : rowSize d S (point d) = 1 := by
  have hm : (fun _ ↦ d) ∈ cube d S := mem_cube.mpr (fun _ _ ↦ rfl)
  rw [rowSize,sum_eq_single_of_mem _ hm (fun u _ hu ↦ by simp [point,hu])]
  simp [point]

theorem join_size {δ : ℝ} (hδ : 0 ≤ δ) (hs : s ∉ S)
    (hb : 16 * (S.card:ℝ) ≤ m * δ^2) (R : Row (Symbol m) m) :
    rowSize d S (joinRow d s S R) ≤
      δ * (rowSize d (insert s S) (leg d (insert s S)) * rowSize d (insert s S) R) := by
  have hm := Fin.pos d
  have hn (L : Row (Symbol m) m) : 0 ≤ rowSize d (insert s S) L := sqrt_nonneg _
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg hδ (mul_nonneg (hn _) (hn _)))
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
  rw [rowSize,sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  apply (strip_operator (d := d) hs (spread (thread d s R))).trans
  have ht := (spread_bound hm (thread d s R)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) (thread_size hs R d) 2)
      (by norm_num))
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hb
    (show 0 ≤ rowSize d (insert s S) (leg d (insert s S)) ^ 2 *
      rowSize d (insert s S) R ^ 2 by positivity)).trans_eq (by ring))

theorem splice_size {δ : ℝ} (hδ : 0 ≤ δ) (hs : s ∉ S) (h : i ≠ j)
    (hb : 16 * (S.card:ℝ) ≤ m * δ^2) {R : Sheet m} (hi : R i = leg d (insert s S)) :
    (∏ k, rowSize d S (splice d s S R i j k)) ≤
      δ * ∏ k, rowSize d (insert s S) (R k) := by
  rw [prod_pair h,prod_pair h (fun k ↦ rowSize d (insert s S) (R k)),mul_assoc δ _ _ |>.symm]
  have he (k) (hk : k ∈ rest i j) :
      rowSize d S (splice d s S R i j k) = rowSize d (insert s S) (R k) := by
    obtain ⟨hj,hk⟩ := mem_erase.mp hk
    simp [splice,hj,(mem_erase.mp hk).1,reduce_size hs]
  rw [prod_congr rfl he]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ ↦ sqrt_nonneg _)
  simp only [splice,ite_true,ite_eq_right h.symm,point_size,mul_one,hi]
  exact join_size hδ hs hb _

def pay (p : Mask m) (S : Positions m) := ∏ t ∈ S, fee m (active p t).card

def network (z : Cell m → ℂ) (p : Mask m) (d : Fin m) (S : Positions m) (R : Sheet m) :=
  ∑ v ∈ cube (fun _ ↦ d) S, score (active p) (tickets z p) S v * rowsValue R v

theorem pay_nn (p : Mask m) (S : Positions m) : 0 ≤ pay p S :=
  prod_nonneg fun _ _ ↦ by unfold fee; positivity

theorem Good.private_link (hz : Good z) {δ : ℝ} (hδ : 0 ≤ δ) (hs : s ∉ S)
    (hb : 16 * (S.card:ℝ) ≤ m * δ^2) (h : i ≠ j) (he : active p s = {i,j})
    (hj : ∀ r ∈ S, r ∉ p j) (hi : p i = insert s S)
    {R : Sheet m} (hl : R i = leg d (insert s S)) (hr : ∀ k u, 0 ≤ R k u)
    (hp : Supported d (active p) (insert s S) R) :
    network z p d (insert s S) R ≤
      δ * pay p (insert s S) * ∏ k, rowSize d (insert s S) (R k) := by
  rw [network,cube_sum hs]
  have ht : network z p d S (splice d s S R i j) ≤
      pay p S * ∏ k, rowSize d S (splice d s S R i j k) :=
    tensor_cube (B := fun t ↦ reserve m (active p t).card) (fun _ ↦ prize_nn _ _)
      (fun _ _ ↦ splice_nn hr _ _) (splice_support hs hi hp) (fun _ ↦ hz.squares _)
  apply le_trans _ (ht.trans ((mul_le_mul_of_nonneg_left (splice_size hδ hs h hb hl)
    (pay_nn p S)).trans ?_))
  · apply sum_le_sum
    intro v hv
    rw [slice_total hs]
    exact mul_le_mul_of_nonneg_left (splice_value hs h he hj hl hr hp hv)
      (prod_nonneg fun _ _ ↦ solo_nonneg (prize_nn _ _) _ _)
  have hx : 1 ≤ fee m (active p s).card := by
    rw [he,card_pair h,fee,reserve,ite_eq_left rfl,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [show pay p (insert s S) = fee m (active p s).card * pay p S from prod_insert hs,
    ← mul_assoc,mul_comm (pay p S) δ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (pay_nn p S) hx) hδ) (prod_nonneg fun _ _ ↦ sqrt_nonneg _)

end
end
end Sudoku.Network.Disc
