module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Parameter
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Scalar.Exterior
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Limit
meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Slab

import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Extract
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Peak
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Moved
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Point
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Ratio
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Scale
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Weight
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Dyadic
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Estimate
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small.Endpoint
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Limit
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Place
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Wall
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Shift

/-! Separated kernels with these two vector coefficients are incompatible. -/

open Lean Elab Command
open QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

set_option pp.fullNames true in
set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  discard <| liftCoreM <| transport
    [`QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.at_chi] slab
