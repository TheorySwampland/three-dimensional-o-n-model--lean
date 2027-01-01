module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Mirror

/-! Node equality transports the physical point terms before either the chain sum or the coefficient sum is taken. -/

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

open Acceleration.Start.Local (Row)
variable {c t : ℝ} {d : ℕ}
    {b : Contact.End F} {i : Fin d}
    {z : Table.Map (Contact.Index d)}
    {f : Table.Map (Site × Fiber F u r V)}

variable {g : Table.Map (Site × Fiber F u r V)} {hv : X ⊆ V}

theorem Respects.piece_eq (h : Respects X a f g) (hv : X ⊆ V) (p : Contact.Setup F T u)
    (hw : Carrier F u r X w) (hv' : Carrier F u r X v) (he : nodes w = nodes v)
    (b : Contact.End F) (i : Fin d) (z : Table.Map (Contact.Index d)) (c : ℝ) (n : ℕ)
    {x : Item} (hx : x ∈ points w) :
    piece T a c b i z f w n x = piece T a c b i z g v n x := by
  obtain ⟨_,hp⟩ := p.ample
  have hx' : x ∈ points v := by rwa [points,← he]
  rw [piece,piece,h _ (chosen_in hv hw hx) _ _
    (edit_supported p b n hw hx) (edit_supported p b n hv' hx') (edit_same hp.margins b n he x)]
  rfl

theorem Respects.step (h : Respects X a f g) (hv : X ⊆ V) (p : Contact.Setup F T u)
    (hc : 1 ≤ c) (b : Contact.End F) (i : Fin d) (hz : ‖z‖ ≤ K)
    (w v : Fiber F u r X) (he : nodes w.val = nodes v.val) :
    Slot.price F a.val w.val *
      N.eval _ (((p.correction b i a z hz V r).discount hc).run (enlarge hv w)) f =
    Slot.price F a.val v.val *
      N.eval _ (((p.correction b i a z hz V r).discount hc).run (enlarge hv v)) g := by
  refine (contact_sum p hz hc a b i (enlarge hv w) f).unique
    ((contact_sum p hz hc a b i (enlarge hv v) g).congr_fun fun n => ?_)
  have hp : points w.val = points v.val := by rw [points,points,he]
  exact sum_congr hp fun x hx =>
    h.piece_eq hv p w.property v.property he b i z c n (hp.symm ▸ hx)

theorem contact {L : Contact.Key F d → ℝ → Table.Map (Contact.Index d)}
    (e : Contact.Plan F L K t) (p : Contact.Setup F T u) (hc : 1 ≤ c)
    (hθ : η.val < θ.val) (hv : X ⊆ V) :
    Invariant hv (e.bare p hc hθ r V) := by
  intro a _ _ j f g h w v he
  change Slot.price F a.val w.val * N.eval _ ((e.rows p hc r V a j).run (enlarge hv w)) f =
    Slot.price F a.val v.val * N.eval _ ((e.rows p hc r V a j).run (enlarge hv v)) g
  simp only [Contact.Plan.rows_run,map_sum,_root_.sum_apply,mul_sum]
  exact sum_congr rfl fun i _ =>
    h.step hv p hc i.1 i.2 ((e.series i).bound j) w v he

theorem drift {L : ℝ → ℝ} {s : NNReal}
    (e : Transfer.VectorSeries.Series L K s t) (hθ : η.val < θ.val) (hK : 1 ≤ K)
    (hf : Fit F) (hv : X ⊆ V) :
    Invariant hv (Transfer.Drift.bare F u r V e hθ hK) := by
  intro a _ _ j f g h w v he
  rw [value,value,drift_read e hθ hK hf,drift_read e hθ hK hf]
  have hp : points w.val = points v.val := by rw [points,points,he]
  exact sum_congr hp fun x hx => congrArg (e.z j * ·)
    (h _ (chosen_in hv v.property hx) _ _ w.property v.property he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component
end
