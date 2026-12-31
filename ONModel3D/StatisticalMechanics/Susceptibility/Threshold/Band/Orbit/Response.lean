module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Parameter
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Orbit.Full
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Limit
meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Slab

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Single
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Continuity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Fraction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Higher
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Ward
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Block
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Cubic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Fraction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Mark
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Cluster
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Inner
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Observation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Outer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Residual
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Sequence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Stationary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Axial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Continuous
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Primary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Linear
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Motion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Rough
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Taylor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Width
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Contact
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Decay
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Deviation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Point.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Fixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Instantaneous
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Orbit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Stationary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Decay
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb.Stationary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Outward

/-! The nonnegative response on each magnetic cluster law. -/

open Lean Elab Command
open QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

set_option pp.fullNames true in
set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  discard <| liftCoreM <| transport
    [`QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.critical_response] slab
