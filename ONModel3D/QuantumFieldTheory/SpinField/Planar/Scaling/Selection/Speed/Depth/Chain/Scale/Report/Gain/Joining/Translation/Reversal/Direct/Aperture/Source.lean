module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Seed

/-! The physical column is unchanged at every site of a packet outside the pinned set. With all sites inactive the same trial has exactly the zero source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000



open Finset
open Recovery.Letter (Word)
open Acceleration.Support (Space)
open Acceleration.Bundle (Sheet)
open Shield.Zoom (Columns)
open Turn.Draw.Local (Panel)

variable (Q₀ : Word A m → Space X₀.F (r/2) r {0})
    (R : Word A m → low Q Δ p)
    (Y : Panel X₀ z g o hp curve M P D)

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}

open Shield.Frontier.Letter.Activation.Record (wordSlope)
open Shield.Frontier.Letter.Activation.Route.Trace.Aperture (restrictSource)
open Reference (Letters)

variable [MeasurableSpace A] (base : Letters (Word A m))
    {U W X : Finset Site} (c : Inputs o) (mask₀ : ℕ → Bool) {u₁ t : ℝ}
    (h₀ : r/2 ≤ u₁)

theorem outside_inputs (hR : Dual z.Y.probe R) (ht : Y.Controlled t)
    (hU : U ⊆ W) (hX : X ⊆ U) :
    ∀ i ∈ X, ∑ w, (if i ∈ U then t * wordSlope (Y.trial base W c mask₀) t i w else 0) •
        (restrict (columns z g Q₀ R) h₀).column w =
      (restrictSource (Euclidean.source X₀ z g) h₀).column i (Y.vector mask₀ t (c,some W)) := by
  intro i hi
  have hh := inputs Q₀ R Y base c mask₀ h₀ hR ht (hX.trans hU) i hi
  simp only [ite_eq_left (hX hi)]
  simp only [ite_eq_left (hU (hX hi))] at hh
  exact hh

theorem empty_inputs (X : Finset Site) (t : ℝ) (W : Finset Site) :
    ∀ i ∈ X, ∑ w, (if i ∈ (∅ : Finset Site) then
        t * wordSlope (Y.trial base W c mask₀) t i w else 0) •
        (restrict (columns z g Q₀ R) h₀).column w =
      (restrictSource (Euclidean.source X₀ z g) h₀).column i 0 := by
  intro i _
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
