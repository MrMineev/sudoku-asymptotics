module

public import Sudoku.RectanglePrune
public import Sudoku.RectangleEncoding

/-! # Kernel certificate for the degree in `m` alone -/

namespace Sudoku.Rect.Circuit
@[expose] public section

set_option maxHeartbeats 128000000
set_option maxRecDepth 30000

theorem trimmed_height : trimmed.height < 2^249 := by decide +kernel

theorem trimmed_gap : trimmed.degree ![0,1,0] ≤ 9 := by decide +kernel

theorem gap_exponent (e : Exponent) (he : e ∈ trimmed.poly.support) : e 1 < 10 := by
  have h := (degree_bound _ trimmed e he).trans trimmed_gap
  simpa [Fin.sum_univ_succ,Nat.lt_succ_iff] using h

theorem first_max : trimmed.degree (slope 0) = 195 := by decide +kernel

theorem first_width : trimmed.degree ![1,0,1] ≤ 195 := by decide +kernel

theorem first_zero : trimmed.encode 0 (2^249) ((2^249)^(110*(195-184))) 110 = 0 := by
  decide +kernel

theorem first_degree (e : Exponent) (he : e ∈ trimmed.poly.support) : e 0 ≤ 184 := by
  have hw (v : Exponent) (hv : v ∈ trimmed.poly.support) (hu : 184 < v 0 + v 1*0) :
      v 1 + 10*v 2 < 110 := by
    have h := (degree_bound _ trimmed v hv).trans first_width
    simp [Fin.sum_univ_succ] at h
    have := gap_exponent v hv
    omega
  simpa using degree_check (by decide) (by decide) trimmed_height first_max first_zero hw
    gap_exponent e he

end
end Sudoku.Rect.Circuit
