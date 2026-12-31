module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Source.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Spectrum

/-! The actual center supplies all spectral, source and normalized marker hypotheses at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Normalize (Slot)

open scoped Classical Topology BoundedContinuousFunction

namespace Signal

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {n m : ℕ} {t D V τ z b b₀ b₁ H : ℝ} {μ : FieldLaw 2}
    {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {U : Reader (A × Tag.Bits)}


open NonGaussian Stress

open Selection.Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Stress.Fusion.Odd (Full)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Equator.Law (dimension)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing}

theorem origin (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ) :
    let Δ := dimension p Q
    let φ := Packet.probe Q c ψ
    Network.Flow.Spectrum Q Δ ∧ Nonempty (Sample ν (normalizedKernel Q)) ∧ Full (normalizedKernel Q) Δ ∧
      (∃ G, Reference.Generates G (normalizedLaw Q)) ∧ Pack.Probe (normalizedLaw Q) φ ∧
      ∃ a > (0:ℝ), ∀ s : Spacing, s.val ≤ 1 →
        a * s.val ^ (2*Δ) ≤ Sphere.form (normalizedLaw Q) Δ s
          ((Sphere.magnetic φ).anchor Δ) ((Sphere.magnetic φ).anchor Δ) := by
  have h := Network.Flow.Spectrum.measured hν hS hp hw hQ
  have hφ := probe_normalized h.system.positive hψ
  exact ⟨h,Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.sample hν hS hp hQ h.system,
    (Speed.Depth.Radial.Magnetic.Spin.measured hν hS hp hw hQ).2.2,Packet.generates hν hS hp hQ,hφ,
    reference hν hS hp hQ h.system.covariance h.system.positive hφ⟩

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
