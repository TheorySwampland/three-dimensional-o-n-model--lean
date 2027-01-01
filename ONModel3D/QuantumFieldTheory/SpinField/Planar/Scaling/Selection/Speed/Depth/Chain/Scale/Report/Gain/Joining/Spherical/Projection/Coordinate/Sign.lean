module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Atom
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The common spin reversal is an isometric involution on the
whole graph space. Its action on the empty reference graph and
the atom prices is explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Network.Flow.Slot (Local Line point)
open Calibration.High
open scoped Ring

namespace Coordinate

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

open Mark (negative)
open Mark.Orbit (push pull turn polarity)
open Letter.Period.Magnetic.Report (vacuum)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem turn_neg {F : Frame κ} (w : Local F u) : turn negative w = w := by
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i => ?_)))
  change Mark.Orbit.changeItem negative (w.val.2 i) = w.val.2 i
  cases w.val.2 i <;> rfl

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem twice {F : Frame κ} (x : Mass F u) : push negative (push negative x) = x := by
  apply N.ext
  intro f
  rw [Mark.Orbit.eval_push,Mark.Orbit.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [Mark.Orbit.pull_at,turn_neg,Mark.Orbit.pull_at,turn_neg,← mul_assoc,← sq]
  rw [← sq_abs,Mark.Orbit.abs_polarity,one_pow,one_mul]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem preserves {F : Frame κ} (x : Mass F u) : ‖push negative x‖ = ‖x‖ := by
  have he (y : Mass F u) : ‖push negative y‖ ≤ ‖y‖ :=
    ((push negative).le_of_opNorm_le (Mark.Orbit.push_norm _) y).trans_eq (one_mul _)
  have hl := he (push negative x)
  rw [twice] at hl
  exact le_antisymm (he x) hl

theorem atomic_sign (w : Local X.F u) :
    push negative (atom X.m.a η w) = polarity negative w.val • atom X.m.a η w := by
  rw [atom,map_smul,Mark.Orbit.push_point,turn_neg,smul_comm]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem vacuum_fixed {F : Frame κ} :
    push negative (vacuum F u η) = vacuum F u η := by
  rw [vacuum,Mark.Orbit.push_point,turn_neg]
  have h : polarity negative Letter.Period.Magnetic.Placement.empty = 1 :=
    by
      unfold polarity Letter.Period.Magnetic.Placement.empty
      exact Finset.prod_eq_one fun i _ => Fin.elim0 i
  rw [h,one_smul]

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
