module

public import Sudoku.RectangleFirstDegree

/-! # Kernel certificate for the joint degree in `m` and `d` -/

namespace Sudoku.Rect.Circuit
@[expose] public section

set_option maxHeartbeats 128000000
set_option maxRecDepth 30000

theorem joint_max : trimmed.degree (slope 1) = 201 := by decide +kernel

theorem joint_width : trimmed.degree ![1,1,1] ≤ 201 := by decide +kernel

theorem joint_zero : trimmed.encode 1 (2^249) ((2^249)^(110*(201-190))) 110 = 0 := by
  decide +kernel

theorem joint_degree (e : Exponent) (he : e ∈ trimmed.poly.support) : e 0 + e 1 ≤ 190 := by
  have hw (v : Exponent) (hv : v ∈ trimmed.poly.support) (hu : 190 < v 0 + v 1*1) :
      v 1 + 10*v 2 < 110 := by
    have h := (degree_bound _ trimmed v hv).trans joint_width
    simp [Fin.sum_univ_succ] at h
    have := gap_exponent v hv
    omega
  simpa using degree_check (by decide) (by decide) trimmed_height joint_max joint_zero hw
    gap_exponent e he

theorem residual_degree : LowDegree residual.poly := by
  rw [← packed_eq,← dag_eq,← poly_prune,← trimmed_eq]
  intro e he
  have := first_degree e he
  have := joint_degree e he
  omega

end
end Sudoku.Rect.Circuit
