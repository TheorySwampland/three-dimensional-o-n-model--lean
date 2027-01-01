module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Forget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Source

/-! Restrict the width interval while keeping the actual choices of the finite support operations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open Real (exp)
variable (sites : W → Finset Site) (w : W)

structure Crops where
  trim : ∀ Y : Finset Site, Y ⊆ X → Record F W η θ B Y
  scope : ∀ Y hy, Scope D (trim Y hy) sites sites id Y
  closed : ∀ Y hy, (trim Y hy).closed
  initial : sites w = ∅
  vacant : (trim ∅ (empty_subset X)).graph w = empty
  quiet : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ j,
    (trim ∅ (empty_subset X)).run a j w = 0

variable {D sites w}

def Crops.tighten (h : Crops D sites w) (ha : η.val < a.val) (hb : a.val < θ.val) :
    Crops (D.tighten ha hb) sites w where
  trim Y hy := (h.trim Y hy).tighten ha hb
  scope Y hy := {
    measurable := measurable_id
    graph := (h.scope Y hy).graph
    position := (h.scope Y hy).position
    outside := fun _ hc => (h.scope Y hy).outside _ (ha.le.trans hc)
    run := fun _ hc => (h.scope Y hy).run _ (ha.le.trans hc) }
  closed Y hy b c hc := h.closed Y hy b c (ha.le.trans hc)
  initial := h.initial
  vacant := h.vacant
  quiet b hc := h.quiet b (ha.le.trans hc)

theorem narrower (hd : D.closed) (ha : η.val < a.val) (hb : a.val < θ.val) :
    (D.tighten ha hb).closed :=
  fun b c hc => hd b c (ha.le.trans hc)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
