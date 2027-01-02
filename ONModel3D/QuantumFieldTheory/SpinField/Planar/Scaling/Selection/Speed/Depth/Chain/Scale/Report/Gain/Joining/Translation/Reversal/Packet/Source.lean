module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Equality

/-! Specify the two facts used from the initial trajectory, on precisely those sites which can occur in the remote packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Packet

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration Acceleration.Start
open Precision.Count (Connected)
open Shield.Zoom (Columns)
open Shield.Final.Frozen (Row)
open Activation.Record (wordSlope)
open Translation (Tilt)

variable {κ : Type} {G : Frame κ} {η χ : Wide} {u r u₁ H δ C : ℝ}
    {A₀ : Type} [Fintype A₀] [Nonempty A₀] [MeasurableSpace A₀]
    {m a : ℕ}
    (T₀ : Tilt A₀) (b₀ : Columns A₀ G u r χ)
    (g₀ : Acceleration.Cluster.Scheme G u₁ r H δ m a)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (S₀ : Acceleration.Start.Source G (r*(1/2+δ)) r χ B)
    (O : Euclidean.Operations G r H δ η χ C)
    (h₀ : r/2 ≤ u) (U₀ S : Finset Site) (t : ℝ) (w : B) (q₀ : Row G u₁ r)

structure PreparedSource : Prop where
  letters : ∀ X, X ⊆ S → ∀ i ∈ X,
    ∑ j, (if i ∈ U₀ then t*wordSlope T₀ t i j else 0) • b₀.column j =
      (Aperture.restrictSource S₀ h₀).column i w
  initial : ∀ X, ∀ hX : Connected H X, X ⊆ S →
    (t,w) ∈ Metric.eball 0 ((((O.insertion X hX).recipe S₀).series.radius)) ∧
    q₀ X = Bundle.extend G r g₀.room X ((((O.insertion X hX).recipe S₀).series.sum (t,w)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Packet
end
