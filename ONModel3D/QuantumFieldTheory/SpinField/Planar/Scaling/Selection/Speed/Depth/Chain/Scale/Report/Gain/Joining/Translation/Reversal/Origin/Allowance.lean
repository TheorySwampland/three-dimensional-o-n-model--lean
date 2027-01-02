module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Billing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Double

/-! Use the same reserve as the rooted operation on every finite subset, including the empty and disconnected domains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source)
open Joining.Precision.Seed (Bare Mark)
open Joining.Precision.Seed.Bare.Rooted (ceiling)
open Joining.Precision.Circuit.Board (RoomFor)
open Shield.Frontier.Letter.Activation.Record
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {θ η : Wide} {X Y Z : Finset Site}
    {u v r B : ℝ} (D : Bare F u r X η θ B) (C L : ℝ)


def reserved : Bare F u r X η θ (ceiling θ B C L) where
  run := D.run
  one := D.one.trans (le_max_left _ _)
  room := D.room
  test := D.test
  cost a ha hb i w := (D.cost a ha hb i w).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans D.one) (le_max_left _ _) _)
      (add_nonneg (Nat.cast_nonneg _) (Acceleration.Start.cost_nonneg _ _)))

theorem reserved_natural (hd : D.Natural) : (reserved D C L).Natural := hd

theorem reserved_compatible {E : Bare F u r Z η θ B} {h : RoomFor r u v u X Y Z}
    (hc : Passive.Compatible h D E) :
    Passive.Compatible h (reserved D C L) (reserved E C L) :=
  ⟨hc.symmetric,hc.adjacent⟩

theorem reserved_double {E : Bare F u r Y η θ B} {I : Bare F u r (X ∪ Y) η θ B}
    {h : RoomFor r u u u X Y (X ∪ Y)} (hc : Passive.Double h D E I) :
    Passive.Double h (reserved D C L) (reserved E C L) (reserved I C L) :=
  ⟨hc.symmetric,hc.insert⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
