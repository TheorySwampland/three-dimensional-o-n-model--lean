module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Parameter
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Critical
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Box
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Limit
meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Left

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Distance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Motion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Motion.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Motion.Travel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Dimension
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Continuity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Action
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Mesh
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Covariance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Grid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Normalize
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Primary
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strict
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Reconstruction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Spectrum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Signal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Standard
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Arm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Count
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Critical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Layout
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Rate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Resolution
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Orbit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Plane
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Finite
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Independence
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Source
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Twist
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Normalization
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Channel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Component
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Joint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.PairProduct
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Point
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Quartet
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Realize
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Rigid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Criterion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Inequality
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Lattice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Sector
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Test
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Travel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Prediction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Aligned
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Aligned
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Positive
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Variance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Lattice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Approximation.Double
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Cut.Factor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Lattice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Resample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Volume
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Budget
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Cube
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Endpoint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Lattice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Layer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.MassBound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Spatial
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Critical

/-! A single scale-invariant cluster on a fixed temperature row supplies a
positive spectral atom below 11/4. The result is independent of which
integer sequence realizes that cluster. -/

open Lean Elab Command
open QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
run_cmd do
  discard <| liftCoreM <| transport
    [`QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.spectral] left

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band

open QuantumFieldTheory.SpinField MeasureTheory
open Critical Critical.Interaction Planar.Scaling
open Planar.Scaling.Thermal
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special (primaryLaws)

theorem spectral (b : Temperature) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState b.value ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ primaryLaws ν S p) :
    let D := dimension p Q
    let e := Dose.Recovery.candidate p Q
    ∃ (μ : Crossing.Spectrum) (r : Bond.Radial Q D μ), r.K = normalizedKernel Q ∧
      Dose.Leg.Geometry r.K D ∧ ∃ y, Primary.Visible r e y := by
  obtain ⟨μ,r,hr,hg,y,⟨hy,_⟩,_⟩ :=
    Shift.QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.spectral
      b hν hS hp hQ
  exact ⟨μ,r,hr,hg,y,hy⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band
