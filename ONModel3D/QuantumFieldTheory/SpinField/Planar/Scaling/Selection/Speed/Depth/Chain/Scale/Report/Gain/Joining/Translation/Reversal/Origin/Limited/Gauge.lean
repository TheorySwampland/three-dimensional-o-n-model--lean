module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.History

/-! Increase the starting width without changing the physical operation. This permits passive letter elimination at each exit in the delayed coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (drop drop_point)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a : Wide} {n i j k l : ℕ} {h : RoomFor r u v u X Y V}
    {D : Bare F u r X η θ B} {E : Bare F u r V η θ C}
    {P : ℕ → N (Mark F u r X)} {Q : ℕ → N (Mark F u r V)} {S : Space F v r Y}
    (ha : η.val < a.val) (hb : a.val < θ.val)

set_option maxHeartbeats 1000000

def gauge (D : Bare F u r X η θ B) (ha : η.val < a.val) (hb : a.val < θ.val) :
    Bare F u r X a θ B where
  run := D.run
  one := D.one
  room := hb
  test := D.test
  cost b h₁ := D.cost b (ha.le.trans h₁)

theorem gauge_natural (hd : D.Natural) : (gauge D ha hb).Natural :=
  fun b c h₁ => hd b c (ha.le.trans h₁)

theorem gauge_compatible (hc : Passive.Compatible h D E) :
    Passive.Compatible h (gauge D ha hb) (gauge E ha hb) :=
  ⟨fun b h₁ => hc.symmetric b (ha.le.trans h₁),fun b h₁ => hc.adjacent b (ha.le.trans h₁)⟩

theorem gauge_exit (hc : Passive.Compatible h D E) (hd : D.Natural) (he : E.Natural)
    (hp : ∀ j, Passive.Accord h θ (P j) S (Q j)) (l k i : ℕ) :
    Passive.Accord h a (endpoint (tighten (marked D) ha hb) P l k i)
      (drop F v r Y hb.le S) (endpoint (tighten (marked E) ha hb) Q l k i) :=
  (gauge_compatible ha hb hc).exit hp (gauge_natural ha hb hd) (gauge_natural ha hb he)
    (le_refl k) l i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
