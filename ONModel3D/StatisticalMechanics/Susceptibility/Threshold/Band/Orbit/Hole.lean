module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Parameter
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Orbit.Comparison
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Limit
meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Slab

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Boundary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Bulk
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Cancel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Interior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Near
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Project
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Reflect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Split
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Tail
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Magnetic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Rate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Boundary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Leg
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Middle
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Near
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Source
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Bounded
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Bounded.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Clip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Clip.Projection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Color
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Error
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Fit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Harmonic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Iterate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Limit.Adjacent
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Limit.Tail
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Mode
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Prediction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Rate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Spin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Summation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Strain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Lower
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Centered
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Replacement
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Center
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Clip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Bounded
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Covariance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Double
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Energy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Finite
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Marginal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Pin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Iterate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Clip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Wall
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Wall
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Center
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Remote

/-! The punctured neighborhood estimate. -/

open Lean Elab Command
open QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

set_option pp.fullNames true in
set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  discard <| liftCoreM <| transport
    [`QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole.estimate] slab
