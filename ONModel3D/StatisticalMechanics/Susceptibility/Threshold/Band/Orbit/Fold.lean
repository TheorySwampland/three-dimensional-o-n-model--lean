module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Parameter
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Orbit.Translate
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Limit
meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Slab

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Induction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Finite
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Triangle
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Wall
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Inner
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Energy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Input
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Loss
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Mirror
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Move
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Polynomial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Positive
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Reflect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Signed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Single
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Source
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Terminal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Wall
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Allowance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Band
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Cover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Cut
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Dominated
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Grid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Grow
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Raise
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Recenter
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Recover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Resample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Root
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Square
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Twelfth

/-! The strict displacement bound. -/

open Lean Elab Command
open QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

set_option pp.fullNames true in
set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  discard <| liftCoreM <| transport
    [`QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold.strict] slab
