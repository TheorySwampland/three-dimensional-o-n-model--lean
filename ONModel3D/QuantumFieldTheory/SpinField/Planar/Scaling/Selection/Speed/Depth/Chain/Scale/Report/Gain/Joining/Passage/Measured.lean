module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Physical

/-! The pinning and hidden tests used to select the two thresholds
are consequences of the measured cluster, on the same spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Selection.Network.Height.Window (readings synth inner outer)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Equator.Window.Prediction (gap)
open Equator.Rigid (normalizedLaw Measured)
open Selection.Network.Eliminate (sampleMesh)
open ContinuousLinearMap (adjoint)
open Selection.Letter.Period (StationaryCoordinates)
open Selection.Network.Height (Hidden half)
open Selection.Network.Eliminate.Origin (Middle)
open Equator.Rigid (Growth)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Contact (model_positive)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen_finite)
open Drive (Physical Exchange Builds Backing Responds)
open Recovery.Layer.Band.Tree (grouped)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ C D q : ℝ} {r₀ : Spacing}

open Joining.Passage (Advances Compares both_comparisons)

theorem comparisons_of_measured (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ δ₀ > (0:ℝ), ∃ ε₀ ∈ Set.Ioc (0:ℝ) δ₀, ∀ᶠ m in atTop,
      Comparisons hν hS p Q (Equator.Law.dimension p Q) m ε₀ δ₀ := by
  have hs := Selection.Network.Eliminate.Origin.Cap.Traction.sealed hν hS hp hw
  have s := Radial.of_measured hν hS hp hw hQ
  obtain ⟨hu,hv⟩ := Selection.Network.Height.Transport.physical hν hS hp hw hQ
  obtain ⟨r,hR,B,hB,hm,D,hD,q,hq,hh⟩ :=
    Selection.Network.Height.Transport.eliminate_of_contours hν hS hp hw hQ s hu hv
  exact comparisons hν hS hp hw hQ hs hR hB hD hq hm hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
end
