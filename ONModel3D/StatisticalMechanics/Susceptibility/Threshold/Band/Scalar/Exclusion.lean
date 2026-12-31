module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Parameter
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Scalar.Wall
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Limit
meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Slab

import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.Exclusion
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.Inner
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Color
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Mesh
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Unit
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Update
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Atomic.Vacuum
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Trajectory
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Arrival
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Axis
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Estimate
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Sum
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Weight
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Arrival
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Product
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Quarter
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Local
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Transfer
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Wall
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Arm
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Bounds
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Leg
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Price
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Coupling
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Arm
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Fixed
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Inner
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Primary
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Scalar
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Sharp
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Signal
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Vector.Trajectory

/-! Read the two distinct coefficients and apply the directional contradiction on
this temperature row. -/

open Lean Elab Command
open QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

set_option pp.fullNames true in
set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  discard <| liftCoreM <| transport
    [`QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.no_regular] slab
