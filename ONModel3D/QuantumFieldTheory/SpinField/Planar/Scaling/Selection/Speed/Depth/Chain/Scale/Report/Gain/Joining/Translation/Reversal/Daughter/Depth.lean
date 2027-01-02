module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.PriceSensor

/-! A stopped internal node reads the sensor at its own remaining depth, for every pattern in the same full-measure set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Daughter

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

include hw hμ in
omit [Nonempty B] in
theorem iterated (p q : ℕ) :
    ∀ᵐ ω ∂μ.toMeasure, (Tree.push (Meet.Terminal.rule hc))^[p]
      (W.sensor.read ((D Δ m)^[p+q] ω)) =
        W.sensor.read ((D Δ m)^[q] ω) := by
  induction q with
  | zero => exact iterate_sensor hc hw hμ p
  | succ q ih =>
    filter_upwards [(preserving hμ m).quasiMeasurePreserving.ae ih] with ω hω
    rw [← Nat.add_assoc,Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact hω

include hw hμ hz hd hH in
theorem stopped (L : Experiment.Layout m) (k : ℕ)
    (x : (L.grow (k+1)).Index) (ha : (L.grow (k+1)).level x ≤ k+1)
    (hx : ∃ z, x = Sum.inr z) :
    ∀ᵐ ω ∂μ.toMeasure,
      Cut.signal (fixedRows (finer Δ m (k+2) o d) (L.grow (k+1)) H ω)
        H (Cut.neutral (L.grow (k+1))) x =
      W.sensor.read ((D Δ m)^[k+2-(L.grow (k+1)).level x] ω) ((L.grow (k+1)).slot x) := by
  obtain ⟨⟨⟨i,z⟩,hi⟩,rfl⟩ := hx
  subst H
  change i+1 ≤ k+1 at ha
  have he := iterated hc hw hμ (i+1) (k+2-(i+1))
  rw [Nat.add_sub_of_le (ha.trans (Nat.le_succ _))] at he
  filter_upwards [he] with ω hω
  have hf : (finer Δ m (k+2) o d).read ω = W.sensor.read ((D Δ m)^[k+2] ω) :=
    funext (Experiment.Domain.finer_box hz o hd (k+2) ω)
  rw [Cut.signal,output_below _ _ _ _ (by omega) _ hi,hf]
  exact congrFun hω z

attribute [local instance 2000] indexDecidable stopDecidable
include hw hμ hz hd hH in
theorem stopping (L : Experiment.Layout m) (k : ℕ)
    (A : Finset (L.grow (k+1)).Index)
    (ha : A ⊆ earlier (L.grow (k+1)) k) (hx : ∀ x ∈ A, ∃ z, x = Sum.inr z) :
    ∀ᵐ ω ∂μ.toMeasure, ∀ x : ↥A,
      signals (finer Δ m (k+2) o d) (L.grow (k+1)) H A ω x =
      W.sensor.read ((D Δ m)^[k+2-(L.grow (k+1)).level x.val] ω) ((L.grow (k+1)).slot x.val) :=
  ae_all_iff.mpr fun x => stopped hc hw hμ hz o hd hH L k x.val
    (mem_filter.mp (ha x.property)).2 (hx _ x.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Daughter
end
