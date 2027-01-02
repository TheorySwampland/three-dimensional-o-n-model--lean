module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Columns
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Source

/-! Read a stationary letter base directly from a realized family and its raw kernel, before any reflection-positivity estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field (Model)
open Critical.Interaction (Kernel Conformal)
open Spherical.Moment (generate Signed)
open scoped Classical Topology

variable {A X Y : Type} [Fintype A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {U : Reader A} {Z : Reference.Detector A X} {φ : X → Y}
    {T : X → Reference.Table A} {k : X → Kernel 2} {d : X → ℝ}

set_option maxHeartbeats 1600000 in
theorem family_base
    (Φ : Reference.Family v.K Z φ (fun _ => U) (fun z => Reference.line (generate (k z))) T)
    (ht : Turns v.U.letter U)
    (hm : ∀ᶠ z in 𝓝[{z | φ z = 0}] (0:X), ∀ μ,
      Reference.Generates (Reference.line (generate (k z))) μ →
        RepresentsCompactMoments μ (k z))
    (hc : ∀ᶠ z in 𝓝[{z | φ z = 0}] (0:X), Conformal (k z) (d z))
    (hs : ∀ᶠ z in 𝓝[{z | φ z = 0}] (0:X), Signed (k z)) :
    ∀ᶠ z in 𝓝[{z | φ z = 0}] (0:X),
      Realization v.K U (Reference.line (generate (k z))) (T z) (Φ.field z) (Φ.letter z) ∧
      Spectrum.Base v.U.letter v.K (Φ.letter z) := by
  have hk : Letter.Packet.Field.Symmetry.Compatible v.U.letter v.K := by
    intro g
    rw [← v.sites g]
    exact v.U.rule g
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds (0:X) Φ.positive),hm,hc,hs] with z hz hb hμ hδ hsign
  have hr := Φ.realizes z (by simpa using hb) hz
  have hl := Spherical.covariance hr.magnetic (hμ _ hr.magnetic) hδ
  have hν := hsign.law hr.magnetic
  have hi := Joining.symmetric hr hk (ht.symmetric (hν.transform_ae hl))
  exact ⟨hr,hr.letter.shift,Meet.Reading.Reverse.positive hr.letter.fixed,
    hi,v.interior,hk,hr.letter.fixed⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart
end
