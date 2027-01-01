module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The support weight leaves three units of exponential cost after paying the physical vacuum test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Finset Real
open Acceleration.Scalar
open Spherical.Projection (Canvas)
open Spherical.Projection.Carrier
open scoped Classical

variable {X G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {b p c D H : ℝ}

theorem scalar_bound {n : ℕ} (hb : 1 ≤ b) (hp : 0 ≤ p)
    (q : G →L[ℝ] ℝ) (hq : ‖q‖ ≤ D * exp ((k:ℝ)*n)) :
    ‖test (scale b p k n q)‖ * exp (3*((k*n:ℕ):ℝ)) ≤ D := by
  have hr := scale_bound hb hp (Nat.cast_nonneg k) (le_refl 4) n hq
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (test_norm _) (exp_pos _).le).trans ?_
  rw [show 4*((k:ℝ)*n) = 3*(k*n) + k*n by ring,exp_add,← mul_assoc] at hr
  exact le_of_mul_le_mul_right hr (exp_pos _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
