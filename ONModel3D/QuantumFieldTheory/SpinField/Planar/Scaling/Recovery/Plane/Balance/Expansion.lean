module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Optimize.Definition

/-! A reflected density has two equal marginals and a controlled drop of fidelity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open scoped Kronecker MatrixOrder
open Optimize (D lift)

variable {I : Type} [Fintype I] [DecidableEq I] {c : ℝ}
    {P Q : Matrix (D I) (D I) ℝ}

/-- The chosen finite reflection expansion has total trace norm at most c. -/
def Expansion (P : Matrix (D I) (D I) ℝ) (c : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (X : J → Matrix I I ℝ),
    P = reflected X ∧ (∑ j, nuclear (X j)) ≤ c

theorem Expansion.nonneg (h : Expansion P c) : 0 ≤ c := by
  obtain ⟨J,_,X,_,hc⟩ := h
  exact (Finset.sum_nonneg fun j _ => nuclear_nonneg (X j)).trans hc

theorem Expansion.lift_trace (h : Expansion P c) (A : Matrix I I ℝ) :
    (P * lift A).trace = 2 * (sndTrace P * A).trace := by
  obtain ⟨J,_,X,rfl,_⟩ := h
  rw [sndTrace_reflected,reflected,marginal,Matrix.sum_mul,Matrix.sum_mul,
    trace_sum,trace_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [lift,Matrix.mul_add,← mul_kronecker_mul,mul_one,trace_add,trace_kronecker,
    Matrix.smul_mul,trace_smul,smul_eq_mul]
  rw [two_mul,mul_comm (X j * A).trace]

theorem Expansion.fourth (h : Expansion P c) (k : Expansion Q c)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hx : P.trace = 1) (hy : Q.trace = 1) :
    fidelity (sndTrace P) (sndTrace Q) ^ 4 ≤ 4 * c * c * fidelity P Q := by
  have hc := h.nonneg
  obtain ⟨J,_,X,rfl,hX⟩ := h
  obtain ⟨L,_,Y,rfl,hY⟩ := k
  rw [sndTrace_reflected,sndTrace_reflected]
  refine (one_reflection X Y hp hq hx hy).trans ?_
  have hf : 0 ≤ (4:ℝ) := by norm_num
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hX hf) hY
      (Finset.sum_nonneg fun j _ => nuclear_nonneg (Y j)) (mul_nonneg hf hc))
    (fidelity_nonneg _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
