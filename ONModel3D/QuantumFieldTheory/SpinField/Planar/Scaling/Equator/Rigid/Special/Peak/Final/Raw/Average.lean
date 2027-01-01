module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Toll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Operator.Result
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp

/-! Integrate the vector probe against the three coordinate ramps.
The resulting Banach vector is a normalized local test up to the
explicit physical scale and Hölder cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

namespace Tile.Regular

variable {P : Tile} {L : ℝ} {q : Point 2}
variable (e : Regular P B L q)
include e

open scoped BoundedContinuousFunction

theorem operator_kernel : Axis.Operator.Kernel e.vector :=
  ⟨e.vector_continuous,fun _ hx => e.vector_zero hx.le⟩

theorem average (z w : Point 2) :
    (∫ x, Axis.ramp x z • e.vector x) w = P.factor⁻¹ * P.test z w := by
  let ev : (Point 2 →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ w
  exact (ev.integral_comp_comm
    (Axis.Operator.kernel_integrable e.operator_kernel z)).symm.trans (e.test_eq z w)

theorem average_test (hC : 1 ≤ C) (h : TestBound L C) (hz : ‖z‖ ≤ 1) :
    Moment.Test B q ((P.factor / P.toll B C) • (∫ x, Axis.ramp x z • e.vector x) :
      Point 2 →ᵇ ℝ) := by
  have hf := e.factor_pos
  have ht := e.toll_pos hC
  convert e.estimate hC h hz using 1
  funext w
  change (P.factor/P.toll B C) * (∫ x, Axis.ramp x z • e.vector x) w = _
  rw [e.average]
  field_simp

end Tile.Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
