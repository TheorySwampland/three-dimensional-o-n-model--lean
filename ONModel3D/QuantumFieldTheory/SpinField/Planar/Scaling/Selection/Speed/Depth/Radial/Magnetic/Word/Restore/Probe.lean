module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Gap.Uniform

/-! The shared normalized probe supplies both the magnetic mesh tests and the signed active arc for the same columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical MeasureTheory Reference Filter Stress
open Chain.Scale.Report.Gain.Joining
open Chain
open Letter.Packet.Field (Model rebase)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedLaw)
open Meet.Restart.Tagged (reader)
open UniqueCFT.Report (Law)
open Packet.Signed.Restart (Bundle Columns)
open Lookup.Symmetry.Interval.Leg (Cell)
open Spherical.Cell (SignedArc)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {Q : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r n m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ θ δ τ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {ρ : Group3 →* Equiv.Perm A} {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {hν : IsFreeBoundaryState NonGaussian.betaChi ν} {hS : IsRawField S}
    {v : Model Q Δ m (A × Tag.Bits)}
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)]
    [BorelSpace (A × Tag.Bits)] {I : Type} {l : Filter I} [l.NeBot] [l.IsCountablyGenerated]
    {P : I → FieldLaw 2} {d₁ : I → ℝ} {q₁ : I → Letters (A × Tag.Bits)}
    {H : I → Reference.Source} {T : I → Reference.Table (A × Tag.Bits)}

omit [l.NeBot] in
set_option maxHeartbeats 1200000 in
theorem probe (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hprobe : Pack.Probe (Q.map fun ω => c.val • ω) ψ)
    (hs : Network.Flow.Spectrum Q Δ)
    (hcol : Columns l Q Δ v (rebase Q c (reader h ψ ξ)) P d₁ q₁ H T)
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S) :
    Pack.Probe (normalizedLaw Q) (Packet.probe Q c ψ) ∧
    SignedArc l Q Δ (Packet.probe Q c ψ) P d₁ ∧
    ∀ᶠ i in l, Noise.Probes (P i) (d₁ i) (Packet.probe Q c ψ) := by
  have htest := Packet.Signal.probe_normalized v.system.positive hprobe
  have hA := (hcol.tests hs hν hS hp hQ (Packet.probe Q c ψ)).1
  refine ⟨htest,hA,?_⟩
  obtain ⟨_,_,_,_,_,hgood⟩ := hA.2.2
  exact hgood.mono fun i hi => Mesh.probes hi.2.1.products hi.2.1.moments htest _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
