module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Disk

/-! Identify the exposed probabilities and the paid graph entries of the actual stopped panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted

open Finset
open Turn.Draw.Local (Panel)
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


variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {X₀ : Supply κ Q Δ p d u η}
    {M a m n ℓ : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw (Slot.scale X₀.F ℓ).val m j i b k C T}
    {g : Cluster.Scheme X₀.F u (Slot.scale X₀.F ℓ).val H δ m a}

local notation "L₀" => low Q Δ p
local notation "B" => X₀.F.ratio.val

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable (K : Word A m → Law A) (p₀ : Law A)
    (Q₀ : Word A m → Space X₀.F ((Slot.scale X₀.F ℓ).val/2) (Slot.scale X₀.F ℓ).val {0})
    {U W : A → Space X₀.F ((Slot.scale X₀.F ℓ).val/2) (Slot.scale X₀.F ℓ).val {0}} {K₁ K₂ t : ℝ}

open Translation (Tilt Positive)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q P₁ D₁ : ℝ} {o : Euclidean.Program X₀.F (Slot.scale X₀.F ℓ).val H δ η θ C}
    {hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}
    (Y : Panel X₀ z g o hp curve M P₁ D₁)
    {R : ℕ} (base : Reference.Letters (Word A m))
    (i₀ : Euclidean.Inputs o) (mask : ℕ → Bool)

local notation "r₃" => Subtype.val (Slot.scale X₀.F ℓ)
local notation "Z" => Y.trial base (box R) i₀ mask
local notation "input" => Y.vector mask t (i₀,some (box R))

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem priced_chart
    (hc : Y.Controlled t)
    (hr : Rows (Euclidean.source X₀ z g) (along (letterColumn X₀ z K p₀ Q₀))
      (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hd : (Z).Disk D P) (ht : |t| < D) (hv : r₃/2 < 1/2) (hA : 1 ≤ X₀.F.protect)
    (hO : ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box R) => Space X₀.F (r₃/2) r₃ {0}) ℝ,
      Probe.Direct θ hA X₀.o ℓ hv R O ∧
      Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k) X₀ K Q₀ O U Z t) :
    let G := fun (x : ↥(box R)) (a : A) =>
      W a + augmented (along (letterColumn X₀ z K p₀ Q₀)) (fun _ => U)
        (fun _ => W) t x.val a (t,input)
    ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box R) => Space X₀.F (r₃/2) r₃ {0}) ℝ,
      Probe.Direct θ hA X₀.o ℓ hv R O ∧
      0 < Chart.valuation O G (fun _ => 1) ∧
      Chart.represents O K (fun _ => Q₀) (fun x => Chart.price Z t x.val) G ∧
      ∀ x : ↥(box R) → Word A m, O (fun i => Q₀ (x i)) = Chart.exposed Z t (box R) x := by
  intro G
  obtain ⟨O,hD,hw₀⟩ := hO
  have he := Y.chart_weight hc base (box R) i₀ mask
  have hG := packet_represents X₀ z g K p₀ Q₀ O input hr hw₀ he
  exact ⟨O,hD,Chart.valuation_pos O K _ _ (hd.positive ht) hG hw₀.1,hG,hw₀.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted
end
