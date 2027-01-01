module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Influence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Restore

/-! Retain the initial reader and the generating function as the signed moving law varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field (Model)
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Recovery.Letter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [TopologicalSpace (A × Tag.Bits)] [OpensMeasurableSpace (Site → A × Tag.Bits)]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m (A × Tag.Bits)}
    {I : Type} {l : Filter I} {P : I → FieldLaw 2} {d₁ : I → ℝ}
    {q₁ : I → Letters (A × Tag.Bits)} {U : Reader (A × Tag.Bits)}
    {F : I → Reference.Source} {T : I → Reference.Table (A × Tag.Bits)}

structure Columns {I : Type} (l : Filter I) (Q : FieldLaw 2) (Δ : ℝ)
    (v : Model Q Δ m (A × Tag.Bits)) (U : Reader (A × Tag.Bits))
    (P : I → FieldLaw 2) (d : I → ℝ) (q : I → Letters (A × Tag.Bits))
    (F : I → Reference.Source) (T : I → Reference.Table (A × Tag.Bits)) : Prop where
  real : ∀ᶠ i in l, Realization v.K U (F i) (T i) (P i) (q i)
  physical : ∃ (k : I → Kernel 2) (D : Seminorm ℝ (SpinTest 2)) (C : ℝ),
    (∀ᶠ i in l, Spherical.Physical Q D C (F i) (P i) (k i) (d i)) ∧
      Spherical.PointLimit l k (normalizedKernel Q) ∧ Spherical.KernelBound l k ∧
      Spherical.Heights l k d Q Δ
  signed : ∀ᶠ i in l, Spherical.SignedLaw (P i)
  center : Tendsto P l (𝓝 (normalizedLaw Q))
  dimension : Tendsto d l (𝓝 Δ)

set_option maxHeartbeats 1200000 in
theorem Columns.tests [l.IsCountablyGenerated]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (z : Columns l Q Δ v U P d₁ q₁ F T)
    (hs : Network.Flow.Spectrum Q Δ)
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (φ : RealTest) :
    Spherical.Cell.SignedArc l Q Δ φ P d₁ ∧ Spherical.PowerBound l F ∧
      (∀ᶠ i in l, Translation (F i) ∧ Cubic (F i)) ∧ ∀ᶠ i in l, Mirrors (P i) := by
  obtain ⟨k,D,C,h,hk,hb,ha⟩ := z.physical
  obtain ⟨G,hG⟩ := Packet.generates hν hS hp hQ
  have hg : ∀ᶠ i in l, Reference.Generates (F i) (P i) := z.real.mono fun _ hi => hi.magnetic
  have hB := Spherical.base v hν hS hp hQ
  have hi := (hg.and h).mono fun _ he => Spherical.realized he.2 hB he.1
  exact ⟨Spherical.Cell.signed_arc hs hG hB hg h z.signed z.center z.dimension hk hb ha φ,
    Spherical.power_bound ((hg.and h).mono fun _ he => ⟨he.1,he.2.experiment⟩),
    ((hg.and hi).and z.signed).mono fun _ he => symmetries he.1.1 he.1.2.2.covariance he.2,
    hi.mono fun _ he => he.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart
end
