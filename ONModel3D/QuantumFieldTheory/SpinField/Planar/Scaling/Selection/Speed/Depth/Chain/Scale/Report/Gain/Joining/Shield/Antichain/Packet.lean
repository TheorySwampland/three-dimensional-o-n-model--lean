module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Stationary

/-! Read an arbitrary stopped test through the physical analytic
column. No test letters outside the central chart enter the valuation. -/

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
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}
local notation "B" => X₀.F.ratio.val

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable (K : Word A m → Law A) (p₀ : Law A)
    (Q₀ : Word A m → Space X₀.F (r/2) r {0})
    {U W : A → Space X₀.F (r/2) r {0}} {K₁ K₂ t : ℝ}

open Translation (Tilt Positive)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Z : Tilt (Word A m)} {τ : ℝ}
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) => Space X₀.F (r/2) r {0}) ℝ)
    (v : Sheet Site (low Q Δ p))

variable (hr : Rows (Euclidean.source X₀ z g) (along (letterColumn X₀ z K p₀ Q₀))
      (fun _ => U) (fun _ => W) K₁ K₂ t)
    (he : Witness (s := s) (h := h) (j := j) (i := i) (b := b) (k := k)
      X₀ K Q₀ O U Z τ)
    (hf : ∀ x ∈ box M, ∀ w, Chart.price Z τ x w = tilt X₀ z v x w)

include hr he hf


attribute [local instance 2000] indexDecidable stopDecidable

theorem stopped_chart (hd : Z.Disk D P) (ht : |τ| < D)
    {μ : ProbabilityMeasure (Field 2)} {R : Reference.Sensor (Field 2) (Word A m)}
    (hb : Z.base = R.draw μ) (c : Rules A m)
    {S : Finset (charts Z M n).Index}
    (ha : ∀ x ∈ S, ∃ y, x = Sum.inr y)
    (hi : Stationary.Interior S M) (f : (↥S → A) → ℝ) :
    let G := fun (x : ↥(box M)) (a : A) =>
      W a + augmented (along (letterColumn X₀ z K p₀ Q₀)) (fun _ => U)
        (fun _ => W) t x.val a (t,v)
    0 < Chart.valuation O G (fun _ => 1) ∧
      markedValue μ R K c (chartPrice hd ht M n) (f ∘ stops S ha) =
        Chart.valuation O G (central c ha f) / Chart.valuation O G (fun _ => 1) := by
  have hh := packet_represents X₀ z g K p₀ Q₀ O v hr he hf
  exact ⟨Chart.valuation_pos O K _ _ (hd.positive ht) hh he.1,
    local_ratio c ha hi K O _ _ (hd.positive ht)
      (fun _ h => mem_union_left _ h) (fun _ h => mem_union_right _ h)
      hb hh he.1 (fun _ => rfl) f⟩

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
