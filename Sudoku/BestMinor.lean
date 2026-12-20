module

public import Sudoku.PinJoint

/-! # Selecting one minor to control all forced envelopes -/

namespace Sudoku.Pinning
@[expose] public section
open Finset Real Network Mesh
open scoped Classical
noncomputable section
variable {m n k : ℕ} {H : Finset (Fin m)} {z : Cell m → ℂ}
  {u v : Fin k ↪ Fin m}

def block (z : Cell m → ℂ) (u v : Fin k ↪ Fin m) (e : Cell k) := z (u e.1,v e.2)

def score (H : Finset (Fin m)) (z : Cell m → ℂ) (u v : Fin k ↪ Fin m) :=
  exp (-((m-H.card-k : ℕ):ℝ) / 2048) * modulus (block z u v)

structure Best (H : Finset (Fin m)) (z : Cell m → ℂ) (u v : Fin k ↪ Fin m) : Prop where
  size : k ≤ m - H.card
  avoids : ∀ i, u i ∉ H
  pos : 0 < modulus (block z u v)
  major : ∀ (j : ℕ), j ≤ m-H.card → ∀ (a b : Fin j ↪ Fin m),
    (∀ i, a i ∉ H) → score H z a b ≤ score H z u v

theorem best_exists (H : Finset (Fin m)) (z : Cell m → ℂ) :
    ∃ k, ∃ u v : Fin k ↪ Fin m, Best H z u v := by
  let S (j : ℕ) := (univ.filter fun p : (Fin j ↪ Fin m) × (Fin j ↪ Fin m) ↦
    ∀ i, p.1 i ∉ H).image fun p ↦ score H z p.1 p.2
  let A := (range (m-H.card+1)).biUnion S
  have mem (x : ℝ) : x ∈ A ↔ ∃ j ≤ m-H.card, ∃ a b : Fin j ↪ Fin m,
      (∀ i, a i ∉ H) ∧ score H z a b = x := by
    simp [A,S,Prod.exists]
  let e : Fin 0 ↪ Fin m := ⟨Fin.elim0,fun i ↦ Fin.elim0 i⟩
  have h₀ : score H z e e ∈ A := (mem _).mpr ⟨0,Nat.zero_le _,e,e,fun i ↦ Fin.elim0 i,rfl⟩
  obtain ⟨x,hx,h⟩ := exists_max_image A id ⟨_,h₀⟩
  obtain ⟨k,hk,u,v,hu,rfl⟩ := (mem x).mp hx
  refine ⟨k,u,v,hk,hu,?_,fun j hj a b ha ↦ h _ ((mem _).mpr ⟨j,hj,a,b,ha,rfl⟩)⟩
  have he : 0 < score H z e e := by simp [score,modulus,Matrix.permanent_isEmpty,exp_pos]
  exact pos_of_mul_pos_right (he.trans_le (h _ h₀)) (exp_pos _).le

theorem envelope_attained (A : Square ℂ n) (w : ℝ) :
    ∃ j ≤ n, ∃ r c : Fin j ↪ Fin n,
      envelope w A = w^(n-j) * ‖(A.submatrix r c).permanent‖ := by
  induction n with
  | zero =>
    exact ⟨0,le_rfl,.refl _,.refl _,by rw [pow_zero,one_mul]; rfl⟩
  | succ n ih =>
    rcases envelope_cases w A with he | ⟨i,l,he⟩
    · exact ⟨n+1,le_rfl,.refl _,.refl _,by rw [Nat.sub_self,pow_zero,one_mul]; exact he⟩
    obtain ⟨j,hj,r,c,h⟩ := ih (minor A i l)
    refine ⟨j,by omega,r.trans ⟨skip i,skip_inj i⟩,c.trans ⟨skip l,skip_inj l⟩,?_⟩
    rw [he,h,show n+1-j = n-j+1 by omega,pow_succ',mul_assoc]
    rfl

private theorem depth_penalty (hn : 2*n ≥ m) (hk : k ≤ n) :
    ((m:ℝ)/10)^(n-k) * k.factorial ≤ n.factorial * exp (-((n-k:ℕ):ℝ)/2048) := by
  have hm : (m:ℝ) ≤ 2*n := by exact_mod_cast hn
  have ht : exp (1/2048) ≤ 3/2 := by
    have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2048)
      (by norm_num : (1:ℝ)/2048 < 1)
    norm_num at h
    linarith
  have he : (m:ℝ)/10 * exp (1/2048) * exp 1 ≤ n := by
    have h := mul_le_mul ht exp_one_lt_d9.le (exp_pos _).le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]
  have hf := factorial_ratio (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk] at hf
  rw [neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),
    div_eq_mul_one_div _ 2048,exp_nat_mul]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp 1 ^ (n-k))
  apply le_trans _ hf
  rw [mul_comm _ (k.factorial:ℝ),mul_assoc,mul_assoc,← mul_pow,← mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)

theorem Best.minors (s : Best H z u v) (hh : 2*H.card ≤ m) :
    MinorBound (m/10) ((m-H.card).factorial * score H z u v) (permMatrix z) H := by
  intro n hn r c hc
  have he : m-H.card = n := by omega
  obtain ⟨j,hj,a,b,h⟩ := envelope_attained ((permMatrix z).submatrix r c) (m/10)
  have hs := s.major j (by omega) (b.trans c) (a.trans r) (fun i ↦ hc (b i))
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  rw [h,score,he,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (depth_penalty (m := m) (by omega) hj)
    (show 0 ≤ modulus (block z (b.trans c) (a.trans r)) by unfold modulus; positivity))
  rw [mul_assoc,modulus,mul_div_cancel₀ _ (by positivity : (j.factorial:ℝ) ≠ 0)]
  exact le_rfl

theorem Best.rescale (s : Best H z u v) {a b : Fin m → ℂ}
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) :
    Best H (Sudoku.rescale z a b) u v := by
  have he {j} (r c : Fin j ↪ Fin m) :
      modulus (block (Sudoku.rescale z a b) r c) = modulus (block z r c) := by
    change modulus (Sudoku.rescale (block z r c) (a ∘ r) (b ∘ c)) = _
    simp [modulus,permanent_rescale,norm_prod,Function.comp,ha,hb]
  refine ⟨s.size,s.avoids,by rw [he]; exact s.pos,?_⟩
  intro j hj r c hr
  rw [score,he,score,he]
  exact s.major j hj r c hr

private theorem Best.unspread {u v : Fin (k+2) ↪ Fin m}
    (s : Best H z u v) (hz : ∀ e, ‖z e‖ = 1) :
    ¬Spread (block z u v) (1/8) := by
  intro hs
  let M := exp (2/2048) * modulus (block z u v)
  have hp := s.pos
  have hu (p : Cuts k) : modulus (block z u v ∘ retain p) ≤ M := by
    let f (a : Pair k) : Fin k ↪ Fin (k+2) :=
      ⟨keep a,(skip_inj a.1).comp (skip_inj a.2)⟩
    have hk := s.size
    have ht := s.major k (by omega) ((f p.1).trans u) ((f p.2).trans v)
      (fun i ↦ s.avoids (f p.1 i))
    rw [score,score,show m-H.card-k = m-H.card-(k+2)+2 by omega,
      Nat.cast_add,Nat.cast_ofNat,show ∀ x : ℝ, -(x+2)/2048 = -x/2048 - 2/2048 by
        intro x; ring,exp_sub,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _),mul_assoc] at ht
    unfold M
    rw [mul_comm]
    exact le_of_mul_le_mul_left ht (exp_pos _)
  have hb := spread_step (fun e ↦ hz (u e.1,v e.2)) hs (show 0 ≤ M by unfold M; positivity) hu
  unfold M at hb
  rw [← mul_assoc,← exp_add] at hb
  exact (mul_lt_of_lt_one_left hp (exp_lt_one_iff.mpr (by norm_num))).not_ge hb

theorem Best.aligned (s : Best H z u v) (hz : ∀ e, ‖z e‖ = 1) (hk : 0 < k) :
    Aligned (block z u v) (1/8) := by
  apply aligned_of_not_spread hk (fun e ↦ hz (u e.1,v e.2)) (by norm_num)
  match k with
  | 0 => omega
  | 1 =>
    rintro ⟨i,j,h,_⟩
    exact h (Subsingleton.elim i j)
  | _+2 => exact s.unspread hz

end
end
end Sudoku.Pinning
