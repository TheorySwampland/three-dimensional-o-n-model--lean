module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Parameter
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Scalar.Control
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Limit
meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Slab

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Probe
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Unit
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.Exterior
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Bound
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Large
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Calibration
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Prepare
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Raw
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Bound
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Bridge
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Coupling
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Lattice
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Gap.Pair
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Anchor
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Extract
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Grid
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Input
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Match
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Signed
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Symmetry
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Wall
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Control
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Input
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Profile
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Ratio
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Start
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Origin
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Window
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Close
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Collar
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Compress
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Panel
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Ratio
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Reader
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Transfer
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit.Upper
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Result
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Sample

/-! The actual outer readings and their magnetic normalization form a single experiment. -/

open Lean Elab Command
open QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

set_option pp.fullNames true in
set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  discard <| liftCoreM <| transport
    [`QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.exterior] slab
