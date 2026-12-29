module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Work at one conformal cluster, in its normalized field unit.
The interior and exterior magnetic spaces use this same probability
law, as do all measurements against the radial Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial

open Critical MeasureTheory NonGaussian QFTInfra.Foundation Stress
open Equator.Rigid (normalizedLaw normalizedKernel Measured Growth normalized_regular)
open Uniqueness.Rank.Radial.Wall.Read (gain space)
open Stress.Insertion.Radial (flow Band)
open Stress.Shear.Net (localSpace)
open Current.Lattice.Unique (outerSpace)
open scoped InnerProductSpace

structure System (Q : FieldLaw 2) (Δ : ℝ) : Prop where
  positive : 0 < gain Q
  covariance : ConformalLaw Q Δ
  regular : FirstZero.RegularLaw (normalizedLaw Q)
  moments : RepresentsCompactMoments (normalizedLaw Q) (normalizedKernel Q)
  geometry : Thermal.Dose.Leg.Geometry (normalizedKernel Q) Δ
  finite : ∀ p : ℝ, FiniteDimensional ℝ (Band (magneticExtension (normalizedKernel Q)) Δ p)
  compact : ∀ t ∈ Set.Ioo (0:ℝ) 1,
    IsCompactOperator (flow (magneticExtension (normalizedKernel Q)) Δ t)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}

theorem of_measured (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) :
    System Q (Equator.Law.dimension p Q) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hQ
  obtain ⟨h₁,h₂,h₃⟩ := Thermal.Dose.Sphere.Scale.measured hν hS hp hw hQ
  exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr hu),
    Uniqueness.Rank.Radial.Wall.conformal hν hS hp hw hQ,
    (normalized_regular hν hS hp hQ hu).1,
    hg.normalized_moments hν hS hp hQ (hw.primary hν hS hp hQ).2.1,h₁,h₂,h₃⟩

theorem System.normalized (s : System Q Δ) : ConformalLaw (normalizedLaw Q) Δ :=
  Recovery.Layer.Match.Sphere.conformal_map s.covariance (gain Q)

abbrev Ambient (Q : FieldLaw 2) := Thermal.Bond.Magnetic (normalizedLaw Q)

abbrev interior (Q : FieldLaw 2) (x : Point 2) (r : Spacing) :=
  localSpace (normalizedLaw Q) x r.val

abbrev exterior (s : System Q Δ) (x : Point 2) (r : Spacing) :=
  outerSpace s.regular.products Δ x r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
end
