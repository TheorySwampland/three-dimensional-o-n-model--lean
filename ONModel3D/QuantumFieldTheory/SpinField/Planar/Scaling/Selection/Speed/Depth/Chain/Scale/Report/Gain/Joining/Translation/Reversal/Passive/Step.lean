module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Bare

/-! An adjoining passive graph keeps its own radius. Readings discard histories that visit any site outside the active part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive

open Finset Filter Network Network.Flow MeasureTheory
open Mark.Tree (nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Channel damp price_damp width_lower width_upper)
open Precision.Circuit.Board (RoomFor)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (marked marked_closed)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide} {n i j k l : ℕ}
    (h : RoomFor r u v u X Y V) (D : Bare F u r X η θ B) (E : Bare F u r V η θ C)
local notation "Active" => Mark F u r X
local notation "Fixed" => Fiber F v r Y
local notation "Both" => Mark F u r V
set_option maxHeartbeats 500000

def Legal (X : Finset Site) (a : Wide) (f : Table.Map Both) : Prop :=
  (∀ w : Both, ¬w.1 ⊆ X → f w = 0) ∧
    ∀ w z : Both, w.1 = z.1 → nodes w.2.val = nodes z.2.val →
      Slot.price F a.val w.2.val * f w = Slot.price F a.val z.2.val * f z

def addGraph (p : Active × Fixed) : Both := (p.1.1,h.joined (p.1.2,p.2))

theorem measurable_addGraph : Measurable (addGraph (F := F) h) :=
  (measurable_fst.comp measurable_fst).prodMk
    (h.measurable_joined.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

def dual (a : Wide) (f : Table.Map Both) : Table.Map (Active × Fixed) :=
  N.pull (addGraph h) (fun p => RoomFor.factor a (p.1.2,p.2))
    (measurable_addGraph h)
    ((RoomFor.measurable_factor a).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    zero_le_one (fun _ => RoomFor.factor_le a _) f

theorem dual_apply (a : Wide) (f : Table.Map Both) (x : Active) (y : Fixed) :
    dual h a f (x,y) = RoomFor.factor a (x.2,y) * f (x.1,h.joined (x.2,y)) :=
  N.pull_apply ..

structure Compatible : Prop where
  symmetric : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val →
    ∀ i (f : Table.Map Both), Legal X a f → ∀ w z : Both,
      w.1 = z.1 → nodes w.2.val = nodes z.2.val →
      Slot.price F a.val w.2.val * N.eval _ (E.visit a i w) f =
        Slot.price F a.val z.2.val * N.eval _ (E.visit a i z) f
  adjacent : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val →
    ∀ i (f : Table.Map Both), Legal X a f → ∀ x : Active, ∀ y : Fixed,
      RoomFor.factor a (x.2,y) * N.eval _ (E.visit a i (x.1,h.joined (x.2,y))) f =
        N.eval _ (N.product (D.visit a i x) (N.dirac y)) (dual h a f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
