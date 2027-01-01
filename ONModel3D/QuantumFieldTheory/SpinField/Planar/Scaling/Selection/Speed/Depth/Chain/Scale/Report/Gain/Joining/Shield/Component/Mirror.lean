module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Localized

/-! A test on the ambient box may only see the sites and unnumbered graph of the local input after its price has been restored. -/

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

variable {U : Finset Site} {f g : Table.Map (Site × Fiber F u r V)}

def Respects (X : Finset Site) (a : Wide)
    (f g : Table.Map (Site × Fiber F u r V)) : Prop :=
  ∀ x ∈ V, ∀ w v : Flow.Family, Carrier F u r X w → Carrier F u r X v →
    nodes w = nodes v → paid a f x w = paid a g x v

def Extends (X Y U : Finset Site) (a : Wide) (v : Flow.Family)
    (f g : Table.Map (Site × Fiber F u r V)) : Prop :=
  ∀ x ∈ V, x ∉ Y → ∀ w t : Flow.Family, Carrier F u r X w → Carrier F u r U t →
    nodes t = nodes w ∪ nodes v → paid a g x t = Slot.price F a.val v * paid a f x w

def value (P : Bare F u r V η θ B) (a : Wide) (i : ℕ)
    (f : Table.Map (Site × Fiber F u r V)) (w : Fiber F u r V) :=
  Slot.price F a.val w.val * N.eval _ (P.run a i w) f

def Invariant (hv : X ⊆ V) (P : Bare F u r V η θ B) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i f g, Respects X a f g →
    ∀ w v : Fiber F u r X, nodes w.val = nodes v.val →
      value P a i f (enlarge hv w) = value P a i g (enlarge hv v)

theorem value_add (P : Bare F u r V η θ B) (Q : Bare F u r V η θ C)
    (a : Wide) (i : ℕ) (f : Table.Map (Site × Fiber F u r V)) (w : Fiber F u r V) :
    value (P.add Q) a i f w = value P a i f w + value Q a i f w := by
  simp only [value,Bare.add,map_add,_root_.add_apply,mul_add]

theorem Invariant.add {hv : X ⊆ V} {P : Bare F u r V η θ B} {Q : Bare F u r V η θ C}
    (h : Invariant hv P) (h' : Invariant hv Q) : Invariant hv (P.add Q) := by
  intro a ha hb i f g hf w v he
  rw [value_add,value_add,h a ha hb i f g hf w v he,h' a ha hb i f g hf w v he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component
end
