module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Packet

/-! On a rectangular trial the actual upper experiment is the original stationary chart on the full box. The test may stop at arbitrarily many different levels. -/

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

open Translation.Placement (Decoder Index Outer finer tests install)
open Experiment.Reading (regroup groupedReader)
open Recovery.Smooth.Exterior.Ball (values)
open Equator.Rigid (normalizedLaw)

omit hr he hf [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem interior_chart (hz : Z.zone ⊆ box M) (S : Finset (charts Z M n).Index) :
    Stationary.Interior S M := by
  intro z _
  exact (mem_union.mp z.property).elim (fun h => hz h) id

theorem rectangular_stop (hd : Z.Disk D P) (ht : |τ| < D)
    {Y : Reference.Reader A} {a₀ : Decoder Index A} (hz : Z.zone ⊆ box M)
    (o : Outer (normalizedLaw Q) (groupedReader Y Δ m) n M Z.zone)
    (hy : ∀ ω, a₀.law (values Translation.Placement.tests ω) = Y.law ω)
    (hb : Z.base = (Translation.Placement.install o).draw (normalizedLaw Q)) (c : Rules A m)
    {S : Finset (charts Z M n).Index}
    (ha : ∀ x ∈ S, ∃ y, x = Sum.inr y) (f : (↥S → A) → ℝ) :
    let G := fun (x : ↥(box M)) (a : A) =>
      W a + augmented (along (letterColumn X₀ z K p₀ Q₀)) (fun _ => U)
        (fun _ => W) t x.val a (t,v)
    0 < Chart.valuation O G (fun _ => 1) ∧
      markedValue (normalizedLaw Q) (regroup (finer Δ m 1 o a₀) m) K c
        (chartPrice hd ht M n) (f ∘ stops S ha) =
        Chart.valuation O G (central c ha f) / Chart.valuation O G (fun _ => 1) := by
  rw [Experiment.Domain.regroup_install hz o hy]
  exact stopped_chart X₀ z g K p₀ Q₀ O v hr he hf hd ht hb c ha (interior_chart hz S) f

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
