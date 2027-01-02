module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Regroup

/-! Although the bottom decoder is placed k+2 levels below its trial, a whole group of children at the price level has the original grouped law for the current magnetic sample. -/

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
theorem stationary_daughter (L : Experiment.Layout m) (k : ℕ) :
    ∀ᵐ ω ∂μ.toMeasure, ∀ z : Site, ∀ h : (k+1,z) ∈ (L.grow (k+1)).nodes,
    daughterLaw H (fixedRows (finer Δ m (k+2) o d) (L.grow (k+1)) H ω)
      (Cut.neutral (L.grow (k+1))) ⟨(k+1,z),h⟩ =
      (groupedReader W Δ m).sensor.read ω z := by
  subst H
  filter_upwards [inner_sensor hc hw hμ k] with ω hω
  intro z h
  have hf : (finer Δ m (k+2) o d).read ω = W.sensor.read ((D Δ m)^[k+2] ω) :=
    funext (Experiment.Domain.finer_box hz o hd (k+2) ω)
  rw [daughter_below,grouped_read,hf]
  exact congrArg Law.array (funext fun j => congrFun hω (child m z j))

include hw hμ hz hd hH in
theorem stationary_product (L : Experiment.Layout m) (k : ℕ) {V : Finset Site}
    (h : ∀ z : ↥V, (k+1,z.val) ∈ (L.grow (k+1)).nodes)
    (x : ↥V → Word B m) (v : Field 2 → ℝ) :
    (∫ ω, (∏ z : ↥V, (daughterLaw H (fixedRows (finer Δ m (k+2) o d)
      (L.grow (k+1)) H ω) (Cut.neutral (L.grow (k+1))) ⟨(k+1,z.val),h z⟩).mass
        (x z)) * v ω ∂μ.toMeasure) =
      ∫ ω, (∏ z : ↥V, ((groupedReader W Δ m).sensor.read ω z.val).mass (x z)) *
        v ω ∂μ.toMeasure := by
  apply integral_congr_ae
  filter_upwards [stationary_daughter hc hw hμ hz o hd hH L k] with ω hω
  exact congrArg (· * v ω) (prod_congr rfl fun z _ =>
    congrArg (fun t : Law (Word B m) => t.mass (x z)) (hω z.val (h z)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
