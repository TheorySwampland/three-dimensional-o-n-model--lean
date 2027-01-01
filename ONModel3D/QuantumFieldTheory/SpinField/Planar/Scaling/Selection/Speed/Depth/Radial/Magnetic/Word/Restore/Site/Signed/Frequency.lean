module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Select

/-! Obtain the signed packet prerequisite from the original orthogonal source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Normalize (Slot)

open scoped Classical Topology BoundedContinuousFunction

namespace Signal

open NonGaussian
open Equator.Law (dimension)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing}

theorem signed_height_choice (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hψ : Pack.Probe (Q.map fun ω => c.val • ω) ψ) :
    ∀ e, Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.SignedSynchronized Q (dimension p Q) (Packet.probe Q c ψ) e := by
  obtain ⟨s,⟨ha⟩,hf,⟨G,hg⟩,hφ,hr⟩ := origin hν hS hp hQ hw hψ
  exact Spherical.Cell.signed_synchronized_height s ha hf hg hφ hr

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
