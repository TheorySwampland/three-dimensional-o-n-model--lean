module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Edit

/-! The price adjustment in a contact row compares the same graph depths in both ambient boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (cell cell_inside leg)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {hv : X ⊆ V} {hw : X ⊆ W}

open Acceleration.Start.Contact (Setup result factor)
open Acceleration.Start.Local.Row (testAt testAt_apply depth)

variable {T : Tuning κ} {c t : ℝ} {l : ℕ}
    {f : Table.Map (Site × Fiber F u r V)} {g : Table.Map (Site × Fiber F u r W)}

theorem across_contact {L : Contact.Key F l → ℝ → Table.Map (Contact.Index l)}
    (e : Contact.Plan F L K t) (p : Setup F T u) (hc : 1 ≤ c)
    (hr : 0 < r) (cv : Collar u r X V) (cw : Collar u r X W) (hθ : η.val < θ.val) :
    Aligned hv hw (e.bare p hc hθ r V) (e.bare p hc hθ r W) := by
  intro a _ _ j w f g he
  change N.eval _ ((e.rows p hc r V a j).run (enlarge hv w)) f =
    N.eval _ ((e.rows p hc r W a j).run (enlarge hw w)) g
  simp only [Contact.Plan.rows_run,map_sum,_root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  exact (he.discount hc (depth w)).correction p i.1 hr cv cw i.2 a
    ((e.series i).z j) ((e.series i).bound j) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
