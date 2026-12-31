module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Parameter
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Orbit.Ready
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Limit
meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Slab

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Change
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Locate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Regular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Action
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Average
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Bare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Center
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cost
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Measurable
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Order
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plan
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Polynomial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Root
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.SignalMoment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Increment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Covariance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Array
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Clip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Comparison
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Conditional
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Difference
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Endpoint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Initial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Plan
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.RawPlan
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Reflection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Small
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Translation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Box
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Control
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Heat
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Palm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Plan
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Prediction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Reverse
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Stage
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Total
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Array
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArrayMass
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArrayMoment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArrayPrediction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArraySixth
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Average
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Cylinder
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Free
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.RawArray
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Uniqueness
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! Comparison of the two rooted nets. -/

open Lean Elab Command
open QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

set_option pp.fullNames true in
set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  discard <| liftCoreM <| transport
    [`QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets.comparison] slab
