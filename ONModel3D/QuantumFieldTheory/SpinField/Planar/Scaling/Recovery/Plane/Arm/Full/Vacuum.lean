module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic
import Mathlib.Tactic.Ring

/-! The finite probability error is the squared norm of the difference
of the two diagonal actions on the vacuum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law

open Filter
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Contact.Outer.Multiply
open Hole (Reading)
open UniqueCFT.Entropy (weight_nonneg)
open scoped Topology

private theorem norm_row_vacuum_sub (f : FunctionSpace) (b : ℕ → Reading) (p : Index) :
    ‖row f p (Wave.state.val p) - Reading.rowMultiplier b p (Wave.state.val p)‖^2 =
      ∑ w : Words p, mass p w * (f p w - (b p.1).wave p w)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [WithLp.ofLp_sub, Pi.sub_apply, row_apply, Reading.rowMultiplier,
    Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  change ‖(f p w : ℂ) * (Real.sqrt (mass p w) : ℂ) -
    ((b p.1).wave p w : ℂ) * (Real.sqrt (mass p w) : ℂ)‖^2 = _
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (weight_nonneg _ _), mul_comm]

/-- Vanishing mean-square row error identifies the two vacuum vectors. -/
theorem vacuum_eq_of_square (V : Ultrafilter Index) (f : FunctionSpace)
    (hf : ∀ p w, |f p w| ≤ 1) (b : ℕ → Reading)
    (hlim : Tendsto (fun p => ∑ w : Words p, mass p w * (f p w - (b p.1).wave p w)^2)
      V (𝓝 0)) :
    op V f hf (Ultra.vector V Wave.state) = Magnetic.op V b (Ultra.vector V Wave.state) := by
  rw [op, Ultra.operator_vector, Ultra.operator_vector, ← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  have h := (Ultra.norm_vector V
    (Ultra.act (seq f hf) Wave.state - Ultra.act (Reading.multiplier b) Wave.state)).pow 2
  have he := tendsto_nhds_unique h (hlim.congr fun p => by
    rw [Submodule.coe_sub, Pi.sub_apply, Ultra.act_apply, Ultra.act_apply]
    exact (norm_row_vacuum_sub f b p).symm)
  exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law
end
