module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Source.Physical

/-! Read the arc, source symmetries, and all reflection estimates
on the same family of field laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter MeasureTheory Critical Stress Reference NonGaussian
open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Letter.Packet.Field (Model)
open scoped Topology

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {I : Type} {l : Filter I} [l.IsCountablyGenerated] {Q : FieldLaw 2} {Δ : ℝ}
    {P : I → FieldLaw 2} {F : I → Reference.Source} {k : I → Kernel 2} {δ : I → ℝ}
    {D : Seminorm ℝ (SpinTest 2)} {C : ℝ} {m : ℕ}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

set_option maxHeartbeats 800000 in
theorem field_tests (v : Model Q Δ m A) (s : Network.Flow.Spectrum Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)
    (hg : ∀ᶠ i in l, Reference.Generates (F i) (P i))
    (h : ∀ᶠ i in l, Spherical.Physical Q D C (F i) (P i) (k i) (δ i))
    (ho : ∀ᶠ i in l, Interaction.OrthogonalLaw (P i))
    (ht : Tendsto P l (𝓝 (normalizedLaw Q)))
    (hd : Tendsto δ l (𝓝 Δ)) (hk : Spherical.PointLimit l k (normalizedKernel Q))
    (hb : Spherical.KernelBound l k) (ha : Spherical.Heights l k δ Q Δ) (ψ : RealTest) :
    Spherical.Cell.Arc l Q Δ ψ P δ ∧ Spherical.PowerBound l F ∧
      (∀ᶠ i in l, Translation (F i) ∧ Cubic (F i)) ∧ ∀ᶠ i in l, Mirrors (P i) := by
  obtain ⟨G,hG⟩ := Packet.generates hν hS hp hQ
  have hB := Spherical.base v hν hS hp hQ
  have hi := (hg.and h).mono fun _ he => Spherical.realized he.2 hB he.1
  exact ⟨Spherical.Cell.arc s hG hB hg h ho ht hd hk hb ha ψ,
    Spherical.power_bound ((hg.and h).mono fun _ he => ⟨he.1,he.2.experiment⟩),
    ((hg.and hi).and ho).mono fun _ he => symmetries he.1.1 he.1.2.2.covariance he.2,
    hi.mono fun _ he => he.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
