module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Section

/-! A single insertion can be divided between two adjoining regions. The input on each side is buffered from the opposite region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

abbrev Program (F : Frame κ) (u r : ℝ) (η θ : Wide) (B : ℝ) :=
  ∀ X : Finset Site, Bare F u r X η θ B

structure Splits (D : Program F u r η θ B) : Prop where
  invariant : ∀ (V : Finset Site) {a : Wide}, η.val ≤ a.val → ∀ i
    {f : Table.Map (Fiber F u r V)}, Stack.Symmetric a f →
    ∀ w z : Fiber F u r V, nodes w.val = nodes z.val →
    Slot.price F a.val w.val * N.eval _ ((plain (D V)).run a i w) f =
      Slot.price F a.val z.val * N.eval _ ((plain (D V)).run a i z) f
  separate : ∀ {X Y V L R : Finset Site}
    (hx : X ⊆ L) (hy : Y ⊆ R)
    (h : RoomFor r u u u X Y V) (h₁ : RoomFor r u u u L Y V)
    (h₂ : RoomFor r u u u R X V), (∀ i ∈ V, i ∈ L ↔ i ∉ R) →
    ∀ {a : Wide}, η.val ≤ a.val → ∀ i {f : Table.Map (Fiber F u r V)}, Stack.Symmetric a f →
    ∀ (w : Fiber F u r X) (z : Fiber F u r Y),
      RoomFor.factor a (w,z) * N.eval _ ((plain (D V)).run a i (h.joined (w,z))) f =
        N.eval _ ((plain (D L)).run a i (enlarge hx w)) (view h₁ a z f) +
        N.eval _ ((plain (D R)).run a i (enlarge hy z)) (view h₂ a w f)

theorem left_room (h : RoomFor r u u u L Y V) (hx : X ⊆ L) : RoomFor r u u u X Y V :=
  ⟨hx.trans h.fst,h.snd,h.left,h.right,fun i hi => h.gap i (hx hi)⟩

theorem right_room (h : RoomFor r u u u X R V) (hy : Y ⊆ R) : RoomFor r u u u X Y V :=
  (left_room h.swap hy).swap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
