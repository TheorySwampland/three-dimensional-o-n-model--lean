module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Distance.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Powers–Størmer bound and the trace-distance lower bound for
the fidelity of real density matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem square_distance_le {P Q : Matrix I I ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    ((CFC.sqrt P - CFC.sqrt Q) * (CFC.sqrt P - CFC.sqrt Q)).trace ≤ nuclear (P-Q) := by
  obtain ⟨U,hU,h⟩ := square_distance_diagonal hp hq
  exact h.trans (diag_nuclear (P-Q) U U hU hU)

theorem fidelity_lower {P Q : Matrix I I ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (htp : P.trace = 1) (htq : Q.trace = 1) :
    1 - nuclear (P-Q) / 2 ≤ fidelity P Q := by
  let A := CFC.sqrt P
  let B := CFC.sqrt Q
  have hs : ((A-B)*(A-B)).trace ≤ nuclear (P-Q) := square_distance_le hp hq
  have hA : A*A = P := CFC.sqrt_mul_sqrt_self P hp
  have hB : B*B = Q := CFC.sqrt_mul_sqrt_self Q hq
  have he : ((A-B)*(A-B)).trace = 2-2*(A*B).trace := by
    rw [mul_sub,sub_mul,sub_mul,trace_sub,trace_sub,trace_sub,hA,hB,htp,htq,
      trace_mul_comm B A]
    ring
  have hOne : ‖(1 : Matrix I I ℝ)‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM,map_one]
    exact ContinuousLinearMap.norm_id_le
  have htrace : (A*B).trace ≤ fidelity P Q := by
    change (A*B).trace ≤ nuclear (A*B)
    have ht := trace_test (A*B) 1 hOne
    rw [Matrix.mul_one] at ht
    exact (le_abs_self _).trans ht
  rw [he] at hs
  linarith only [hs,htrace]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
