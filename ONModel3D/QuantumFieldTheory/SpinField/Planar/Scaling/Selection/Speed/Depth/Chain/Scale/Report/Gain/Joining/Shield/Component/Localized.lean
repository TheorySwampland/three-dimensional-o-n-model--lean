module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Position

/-! Pull the test back to one occupied position, with its physical graph price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Network.Flow.Room (slot_eq)
open scoped Classical

variable {κ I Z J Q : Type} {F : Frame κ} {T : Tuning κ}
    {u r B C K : ℝ} {X Y V : Finset Site} {a η θ : Wide}
    {w v : Flow.Family} {m l n : ℕ}

def probe (V : Finset Site) (S : Finset Site) (d : Label I Z)
    (f : Table.Map (State I Z F u r X)) :=
  inspect S d (restrictTest V f)

def paid (a : Wide) (f : Table.Map (Site × Fiber F u r V)) (x : Site) (w : Flow.Family) :=
  if h : Carrier F u r V w then Slot.price F a.val w * f (x,⟨w,h⟩) else 0

theorem pay (a : Wide) (f : Table.Map (Site × Fiber F u r V)) (t : Site × Fiber F u r V) :
    Slot.price F a.val t.2.val * f t = paid a f t.1 t.2.val := by
  rw [paid,dite_eq_left t.2.property]

variable {S : Finset Site} {d : Label I Z} {f : Table.Map (State I Z F u r X)}

theorem inspect_zero_outside (S : Finset Site) (d : Label I Z)
    (f : Table.Map (State I Z F u r X)) {x : Site} (hx : x ∈ V) (hx' : x ∉ X)
    (w : Fiber F u r V) : probe V S d f (x,w) = 0 :=
  inspect_zero (inside_test _) x hx hx' w

theorem pay_outside {x : Site} (hx : x ∈ V) (hx' : x ∉ X)
    (w : Flow.Family) : paid a (probe V S d f) x w = 0 := by
  unfold paid
  split
  · rw [inspect_zero_outside _ _ _ hx hx',mul_zero]
  rfl

theorem pay_inside (hv : X ⊆ V) (hs : S ⊆ X) {x : Site} (hx : x ∈ X)
    (w : Fiber F u r X) :
    paid a (probe V S d f) x w.val = Slot.price F a.val w.val * f (d,insert x S,w) := by
  have hy : sites (d,insert x S,w) ⊆ X := insert_subset hx hs
  refine (pay a (probe V S d f) (x,enlarge hv w)).symm.trans ?_
  change Slot.price F a.val w.val * probe V S d f (x,enlarge hv w) = _
  rw [probe,inspect_nest hv hs d _ hx,restrict_apply,retain_nest,one_mul,trim_nest hv hy]

theorem chosen_in (hv : X ⊆ V)
    (hw : Carrier F u r X w) {x : Item} (hx : x ∈ points w) :
    Contact.cell F u r V x ∈ V := by
  obtain ⟨hx,_⟩ := mem_filter.mp hx
  obtain ⟨i,rfl⟩ := mem_nodes.mp hx
  exact (Contact.cell_inside (hw.enlarge le_rfl hv) i).1

theorem counted (hv : X ⊆ V)
    (w : Fiber F u r X) (d : Label I Z) (S : Finset Site) (f : Table.Map (State I Z F u r X))
    (x : Item) :
    Slot.price F a.val w.val * probe V S d f (Contact.cell F u r V x,enlarge hv w) =
      paid a (probe V S d f) (Contact.cell F u r V x) w.val :=
  pay _ _ (Contact.cell F u r V x,enlarge hv w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component
end
