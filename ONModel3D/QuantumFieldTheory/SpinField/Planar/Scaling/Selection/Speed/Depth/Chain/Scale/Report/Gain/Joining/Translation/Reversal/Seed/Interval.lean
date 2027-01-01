module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Decoupled

/-! A single natural generator supplies the forward and reverse operations on either side of a shared intermediate width. -/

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

def portion (ha : η.val ≤ a.val) (hab : a.val < b.val) (hb : b.val ≤ θ.val) :
    Record F W a b B X where
  graph := D.graph
  measured := D.measured
  used := D.used
  run := D.run
  one := D.one
  room := hab
  test := D.test
  support := D.support
  cost c hc hc' := D.cost c (ha.trans hc) (hc'.trans hb)

variable {T : Reading W} {D}

theorem closed_portion (h : D.closed) (ha : η.val ≤ a.val)
    (hab : a.val < b.val) (hb : b.val ≤ θ.val) : (D.portion ha hab hb).closed :=
  fun c d hc hcd hd => h c d (ha.trans hc) hcd (hd.trans hb)

theorem Scaled.portion (h : D.Scaled T) (ha : η.val ≤ a.val)
    (hab : a.val < b.val) (hb : b.val ≤ θ.val) : (D.portion ha hab hb).Scaled T :=
  ⟨fun c d hc hcd hd => h.scale c d (ha.trans hc) hcd (hd.trans hb)⟩

theorem Velocity.portion (h : D.Velocity T) (ha : η.val ≤ a.val)
    (hab : a.val < b.val) (hb : b.val ≤ θ.val) : (D.portion ha hab hb).Velocity T :=
  fun c hc hc' => h c (ha.trans hc) (hc'.trans hb)

open UniqueCFT.Report (Law)
variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} {Q : Ω → I → Law Z} {c₀ : ℝ} {g : (I → Z) → ℝ}

theorem Decoupled.front (h : D.Decoupled T c₀ μ Q g)
    (ha : η.val < a.val) (hb : a.val ≤ θ.val) :
    (D.portion le_rfl ha hb).Decoupled T c₀ μ Q g :=
  ⟨h.width,h.positive,h.scaled.portion le_rfl ha hb,h.velocity.portion le_rfl ha hb,
    h.bounds,h.initial⟩

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
