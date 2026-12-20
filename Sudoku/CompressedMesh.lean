module

public import Sudoku.CompressedTilt
public import Sudoku.TotalBound
public import Sudoku.RectangleMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mesh bounds in the number of distinct variables -/

namespace Sudoku.Mesh
@[expose] public section
open Real Finset
open scoped Classical
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J] {m n q : ℕ} {ζ : ℂ} {ρ : ℝ}

def compressed (ζ : ℂ) (q : ℕ) (p : Cell m → J) (S : Set (Cell m → ℂ)) :=
  (∑ w : J → Fin q, S.indicator (fun z ↦ ‖integrand z‖) (phase ζ (w ∘ p))) /
    (q:ℝ)^Fintype.card J

omit [Fintype J] in
theorem rank_le (p : Cell m → J) : rank p ≤ m^2 :=
  card_image_le.trans_eq (by simp [Cell,sq])

omit [Fintype J] in
theorem rank_loss (p : Cell m → J) (f : Cell n → Cell m) (hf : Function.Injective f) :
    n^2 - rank (p ∘ f) ≤ m^2 - rank p := by
  let S := univ.image f
  have he : S.card = n^2 := by rw [show S = univ.image f from rfl,card_image_of_injective _ hf]; simp [Cell,sq]
  have hh := card_sdiff_add_card_eq_card (subset_univ S)
  rw [he,card_univ,show Fintype.card (Cell m) = m^2 by simp [Cell,sq]] at hh
  have ht : rank p ≤ (univ \ S).card + rank (p ∘ f) := by
    have hu : (univ \ S) ∪ S = univ := by ext i; simp
    unfold rank
    conv_lhs => rw [← hu,image_union]
    apply (card_union_le _ _).trans
    apply Nat.add_le_add card_image_le
    simp [S,image_image,Function.comp_def]
  omega

theorem compressed_close [NeZero q] (hz : IsPrimitiveRoot ζ q) (hm : 20000000000 ≤ m)
    (hr : 0 ≤ ρ) (hq : 16*m^2 ≤ q) (hd : 6*(tolerance + 16/q) ≤ (1/10000000000 : ℝ)^2)
    (ht : log m + 1 ≤ tilt m ρ) (p : Cell m → J) (K : ℕ) :
    compressed ζ q p {z | Close z tolerance ∧ Many ρ K z} ≤
      mass m ^ rank p * exp (allowance 401000000000 q m - K * tilt m ρ) := by
  have hm' : 0 < m := by omega
  have hq' : 4*m < q := by have := Nat.le_self_pow (by decide : 2 ≠ 0) m; omega
  have hp := mass_pos hm'
  have hqp := NeZero.pos q
  rw [compressed,div_le_iff₀ (by positivity)]
  apply (compressed_cover hz hm hr hq hd p K).trans
  have hc := pow_le_pow_left₀ (cost_nonneg ζ q m ρ) (cost_bound hz hm hq' ht) (rank p)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)) (exp_pos _).le) (sq_nonneg _)).trans
  have he : ((q:ℝ)^m)^2 = exp (2 * log q * m) := by
    rw [show 2 * log q * m = 2 * ((m:ℝ) * log q) by ring,
      show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_nat_mul,exp_nat_mul,exp_log (by positivity)]
  rw [he,mul_pow,mul_pow (mass m),← exp_nat_mul,
    show (4:ℝ)^m = exp (m * log 4) by rw [exp_nat_mul,exp_log (by norm_num)]]
  have ha : (rank p:ℝ)*(700000001/m) ≤ 700000001*m := by
    have hl : (rank p:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast rank_le p
    exact (mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ 700000001/m)).trans_eq
      (by field_simp)
  have hb : exp (2 * log q * m) * exp (400000000000*m - K * tilt m ρ) *
      exp (m * log 4) * exp (rank p * (700000001/m)) ≤
      exp (allowance 401000000000 q m - K * tilt m ρ) := by
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp,allowance]
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4))
      (Nat.cast_nonneg (α := ℝ) m)]
  have hu : rank p ≤ Fintype.card J := card_le_univ _
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by positivity)) (by positivity))
  rw [show (q:ℝ)^Fintype.card J = (q:ℝ)^rank p * (q:ℝ)^(Fintype.card J - rank p) by
    rw [← pow_add,Nat.add_sub_of_le hu]]
  exact le_of_eq (by ring)

theorem compressed_le_one [NeZero q] (hz : IsPrimitiveRoot ζ q) (p : Cell m → J) :
    compressed ζ q p Set.univ ≤ 1 := by
  have hp := NeZero.pos q
  rw [compressed,Set.indicator_univ,div_le_iff₀ (by positivity)]
  have h (w : J → Fin q) : ‖integrand (phase ζ (w ∘ p))‖ ≤ 1 := by
    have hu (e) : ‖phase ζ (w ∘ p) e‖ = 1 := by simp [phase,hz.norm'_eq_one hp.ne']
    rw [modulus_pow hu]
    exact pow_le_one₀ (by unfold modulus; positivity) (modulus_le hu)
  apply (sum_le_sum fun w _ ↦ h w).trans_eq
  simp

theorem compressed_step [NeZero q] (hz : IsPrimitiveRoot ζ q) (p : Cell (n+2) → J)
    {B : ℝ} (ih : ∀ f : Cell n → J,
      compressed ζ q f Set.univ ≤ mass n ^ rank f * exp (allowance B q n))
    (hn : 0 < n)
    (hc : ((n+2 : ℕ) : ℝ)^4 * exp (-((n+2 : ℕ) : ℝ)^2 * gain) * mass n ^ (n^2) ≤
      mass (n+2) ^ ((n+2)^2) * exp (-((n+2 : ℕ) : ℝ)^2 * gain / 2)) :
    compressed ζ q p {z | ¬Close z tolerance} ≤ mass (n+2) ^ rank p *
      exp (-((n+2 : ℕ) : ℝ)^2 * gain / 2 + allowance B q n) := by
  let d := exp (-((n+2 : ℕ) : ℝ)^2 * gain)
  let r := (n+2)^2 - rank p
  have hn' := mass_pos hn
  have hm := mass_pos (show 0 < n+2 by omega)
  have hd : 0 < d := exp_pos _
  have hp := NeZero.pos q
  have ht (u : Cuts n) :
      compressed ζ q (p ∘ retain u) Set.univ * mass (n+2)^r ≤
        mass n ^ (n^2) * exp (allowance B q n) := by
    have hl := rank_loss p _ (retain_injective u)
    apply (mul_le_mul_of_nonneg_right (ih _) (by positivity)).trans
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have hu := pow_le_pow_of_le_one hm.le (Rect.mass_unit _) hl
    apply (mul_le_mul_of_nonneg_left (hu.trans (pow_le_pow_left₀ hm.le
      (Rect.mass_antitone (by omega : n ≤ n+2)) _)) (by positivity)).trans_eq
    rw [← pow_add,Nat.add_sub_of_le (rank_le _)]
  have hs : compressed ζ q p {z | ¬Close z tolerance} ≤
      d * ∑ u : Cuts n, compressed ζ q (p ∘ retain u) Set.univ := by
    unfold compressed
    rw [← sum_div,← mul_div_assoc,sum_comm, mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro w _
    simp only [Set.indicator_univ]
    by_cases h : Close (phase ζ (w ∘ p)) tolerance
    · rw [Set.indicator_of_notMem (by simpa using h)]
      exact mul_nonneg hd.le (sum_nonneg fun _ _ ↦ norm_nonneg _)
    rw [Set.indicator_of_mem (show phase ζ (w ∘ p) ∈ {z | ¬Close z tolerance} from h)]
    have he : ¬Close (phase ζ (w ∘ p)) (4*(tolerance/4)) := by rwa [show 4*(tolerance/4) = tolerance by ring]
    obtain ⟨u,hu⟩ := deletion (fun e ↦ by simp [phase,hz.norm'_eq_one hp.ne'])
      (by unfold tolerance; positivity) he
    exact hu.trans (mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun v ↦ ‖integrand (phase ζ (w ∘ (p ∘ retain v)))‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ u)) hd.le)
  have he : (Fintype.card (Cuts n) : ℝ) ≤ ((n+2 : ℕ) : ℝ)^4 := by
    simp only [Cuts,Pair,Fintype.card_prod,Fintype.card_fin]
    rw [show ((n+2 : ℕ) : ℝ)^4 = ↑(((n+2)*(n+2))*((n+2)*(n+2))) by push_cast; ring]
    gcongr <;> omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < mass (n+2)^r)
  apply (mul_le_mul_of_nonneg_right hs (by positivity)).trans
  rw [mul_assoc,Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ ht u) hd.le).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity)) hd.le).trans
  rw [← mul_assoc,mul_comm d,← mul_assoc,mul_right_comm (mass (n+2)^rank p),← pow_add,
    Nat.add_sub_of_le (rank_le p),exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (exp_pos _).le

end
end
end Sudoku.Mesh
