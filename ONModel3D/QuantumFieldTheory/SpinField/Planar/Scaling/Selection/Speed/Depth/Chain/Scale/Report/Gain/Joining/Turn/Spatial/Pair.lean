module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Rectangle

/-! One and the same physical tester prices all corrected measurements, as well as the positive denominator and the unlabelled word law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open Precision Precision.Seed
open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (Trajectory Reading tilt)
open Acceleration.Menu (Column Signal)

open Precision.Seed.Bare Precision.Seed.Bare.Rooted

namespace Physical.TreeLaw

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n ℓ : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw (Slot.scale X₀.F ℓ).val m j i b k C T)
    (g : Cluster.Scheme X₀.F u (Slot.scale X₀.F ℓ).val H δ m a)

local notation "L₀" => low Q Δ p
local notation "B" => X₀.F.ratio.val

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable (K : Word A m → Law A) (p₀ : Law A)
    (Q₀ : Word A m → Space X₀.F ((Slot.scale X₀.F ℓ).val/2) (Slot.scale X₀.F ℓ).val {0})
    {U W : A → Space X₀.F ((Slot.scale X₀.F ℓ).val/2) (Slot.scale X₀.F ℓ).val {0}} {K₁ K₂ t : ℝ}

open Translation (Tilt Positive)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Z : Tilt (Word A m)} {τ : ℝ}
    (v : Sheet Site (low Q Δ p))

variable (hr : Rows (Euclidean.source X₀ z g) (along (letterColumn X₀ z K p₀ Q₀))
      (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hf : ∀ x ∈ box M, ∀ w, Chart.price Z τ x w = tilt X₀ z v x w)

include hr hf


attribute [local instance 2000] indexDecidable stopDecidable

open Translation.Placement (Decoder Index Outer finer tests install)
open Experiment.Reading (regroup groupedReader)
open Recovery.Smooth.Exterior.Ball (values)
open Equator.Rigid (normalizedLaw)

set_option maxHeartbeats 1200000 in
theorem paired_chart (hd : Z.Disk D P) (ht : |τ| < D)
    {Y : Reference.Reader A} {dec : Decoder Index A} (hz : Z.zone ⊆ box M)
    (o : Outer (normalizedLaw Q) (groupedReader Y Δ m) n M Z.zone)
    (hy : ∀ ω, dec.law (values Translation.Placement.tests ω) = Y.law ω)
    (hb : Z.base = (Translation.Placement.install o).draw (normalizedLaw Q))
    (hv : (Slot.scale X₀.F ℓ).val/2 < 1/2)
    (hA : 1 ≤ X₀.F.protect)
    (hO : ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Space X₀.F ((Slot.scale X₀.F ℓ).val/2) (Slot.scale X₀.F ℓ).val {0}) ℝ,
      Probe.Direct θ hA X₀.o ℓ hv M O ∧
      Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k) X₀ K Q₀ O U Z τ) :
    let G := fun (x : ↥(box M)) (a : A) =>
      W a + augmented (along (letterColumn X₀ z K p₀ Q₀)) (fun _ => U)
        (fun _ => W) t x.val a (t,v)
    ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Space X₀.F ((Slot.scale X₀.F ℓ).val/2) (Slot.scale X₀.F ℓ).val {0}) ℝ,
      Probe.Direct θ hA X₀.o ℓ hv M O ∧
      0 < Chart.valuation O G (fun _ => 1) ∧
      Chart.represents O K (fun _ => Q₀) (fun x => Chart.price Z τ x.val) G ∧
      (∀ x : ↥(box M) → Word A m, O (fun i => Q₀ (x i)) = Chart.exposed Z τ (box M) x) ∧
      ∀ (c : Rules A m) (S : Finset (charts Z M n).Index)
        (ha : ∀ x ∈ S, ∃ y, x = Sum.inr y) (f : (↥S → A) → ℝ),
        markedValue (normalizedLaw Q) (regroup (finer Δ m 1 o dec) m) K c
          (chartPrice hd ht M n) (f ∘ stops S ha) =
          Chart.valuation O G (central c ha f) / Chart.valuation O G (fun _ => 1) := by
  intro G
  obtain ⟨O,hD,he⟩ := hO
  have hG := packet_represents X₀ z g K p₀ Q₀ O v hr he hf
  refine ⟨O,hD,Chart.valuation_pos O K _ _ (hd.positive ht) hG he.1,hG,he.1,?_⟩
  intro c S ha f
  exact (rectangular_stop X₀ z g K p₀ Q₀ O v hr he hf hd ht hz o hy hb c ha f).2

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
