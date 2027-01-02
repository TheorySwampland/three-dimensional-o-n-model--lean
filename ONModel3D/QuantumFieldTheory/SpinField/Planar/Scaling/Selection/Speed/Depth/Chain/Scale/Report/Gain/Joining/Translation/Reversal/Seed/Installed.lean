module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.PriceSensor

/-! Use the very same installed sensor for each marked or unmarked integral on the complete rectangular chart. The factor depending on the other private letters remains arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset MeasureTheory Reference Critical
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (child)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m : ℕ} {L : Experiment.Layout m} {i k : ℕ}
open Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Scaling.Selection.Letter.Packet.Field (Realizes)
open Scaling.Selection.Letter.Packet.Sensor (D preserving)
variable {K : Channel (width m) B} {q : Letters B} {W : Reader B}
    {μ : FieldLaw 2} {a Δ : ℝ} (hc : Meet.Mixing.Interior K)
    (hw : Realizes μ Δ K q W a) (hμ : ConformalLaw μ Δ)
open Experiment.Reading (groupedReader grouped_read)
open Translation.Placement (Outer Decoder Index finer tests install)
open Recovery.Smooth.Exterior.Ball (values)
variable {C : Type} [Fintype C] {Y : Reader C} {N n : ℕ} {Z : Finset Site}
    {d : Decoder Index B} (hz : Z ⊆ box N) (o : Outer μ Y n N Z)
    (hd : ∀ ω, d.law (values Translation.Placement.tests ω) = W.law ω)
    {H : Word B m → Law B} (hH : H = Meet.Terminal.rule hc 0)

include hw hμ hz hd hH in
theorem installed_product (o₀ : Outer μ (groupedReader W Δ m) n N Z)
    (L : Experiment.Layout m) (k : ℕ) {V : Finset Site}
    (h : ∀ z : ↥V, (k+1,z.val) ∈ (L.grow (k+1)).nodes)
    (x : ↥V → Word B m) (v : Field 2 → ℝ) :
    (∫ ω, (∏ z : ↥V, (daughterLaw H (fixedRows (finer Δ m (k+2) o₀ d)
      (L.grow (k+1)) H ω) (Cut.neutral (L.grow (k+1))) ⟨(k+1,z.val),h z⟩).mass
        (x z)) * v ω ∂μ.toMeasure) = Shield.Zoom.signedMass (Translation.Placement.install o₀) μ V v x := by
  rw [Experiment.Domain.install_box hz o₀]
  exact stationary_product hc hw hμ hz o₀ hd hH L k h x v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
