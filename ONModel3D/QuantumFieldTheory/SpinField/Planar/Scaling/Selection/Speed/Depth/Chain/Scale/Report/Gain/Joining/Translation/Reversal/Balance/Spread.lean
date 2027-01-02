module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Shell.Transport

/-! The exterior shell is used only when the input reports no site. Any transformation of the shell therefore transports the actual response at the indicated weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Finset
open scoped Classical Topology
open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000
open Precision.Count (Connected)
variable {H : ℝ} (v₀ : ℝ)

open Calibration.Parent.Seed.Shell renaming shell → rim

theorem spread_compare {L M₀ : Type} [MeasurableSpace L] [MeasurableSpace M₀]
    {p : Site → Site} (hi : Function.Injective p) (he : (rim X).image p = rim Y)
    (μ : N (Site × L)) (ν : N (Site × M₀))
    (f : Table.Map (Site × L)) (g : Table.Map (Site × M₀)) (a b : ℝ)
    (h : ∀ z ∈ rim X, a * N.eval _ μ (Bare.directed X z f) =
      b * N.eval _ ν (Bare.directed Y (p z) g)) :
    a * N.eval _ (Bare.spread X μ) f = b * N.eval _ (Bare.spread Y ν) g := by
  rw [Bare.spread_eval,Bare.spread_eval,← he,card_image_of_injective _ hi,sum_image hi.injOn,
    mul_left_comm a,mul_left_comm b]
  congr 1
  rw [mul_sum,mul_sum]
  exact sum_congr rfl h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
