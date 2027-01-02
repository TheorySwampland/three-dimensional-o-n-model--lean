module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Payment

/-! The actual front and exterior payments restore exactly the same pointwise value at the incoming and the outgoing fees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {u r v b K s r' : ℝ} {X U B C : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family}
open Transfer (amount)
open Diamond (Natural Linked)
open Scaling.Selection.Letter.Period.Magnetic (N)
variable {a : Wide} {c : ℝ}
    {P : Table.Map (Site × Fiber F u r X)} {Q : Table.Map (Site × Fiber F u r U)}
variable {η θ χ : Wide} {L : ℝ} {w₀ : Fiber F u r U} {p₀ : Fiber F v r {i}}
open Shield.Frontier.Letter.Activation.Route.Band (front probe front_value probe_read)
open Precision.Seed (Bare)

theorem net_held (a : Wide) (c : ℝ) (i x : Site) (f : Table.Map (Site × Fiber F u r U)) :
    Component.net c a (fixed (single i f)) x = Component.net c a f i := by
  funext y
  simp only [single_held,Component.net,held_price]

variable (hc : 1 ≤ c) (hi : i ∈ U)
include hc hi

theorem front_test (w : Fiber F u r U) :
    HasPrice a c w.val (fixed (front a a w.val i Q))
      (Component.net c a (fixed (single i Q))) := by
  intro y
  rw [net_held]
  change Slot.price F a.val y.2.val * fixed (front a a w.val i Q) (y.1,y.2) = _
  rw [fixed_apply]
  exact front_value (net_pay hc a Q) le_rfl w.property hi y.2

theorem probe_test (hχ : a.val ≤ χ.val) (hv : v ≤ u) (p : Fiber F v r {i}) :
    HasPrice a c p.val (fixed (Band.probe a χ Q p))
      (Component.net c a (fixed (single i Q))) := by
  intro y
  rw [net_held]
  change Slot.price F a.val y.2.val * fixed (Band.probe a χ Q p) (y.1,y.2) = _
  rw [fixed_apply,mul_left_comm (Transfer.amount c p.val)]
  exact probe_read (net_pay hc a Q) hχ hv hi p y.2

theorem exact_front (D : Bare F u r {i} η θ L) (hD : D.Natural)
    (ha : η.val ≤ a.val) (hθ : a.val ≤ θ.val)
    (w : Fiber F u r U) (p : Fiber F u r {i}) (j : ℕ) :
    Component.value D θ j (fixed (front a θ w.val i Q)) p =
      Component.value D a j (fixed (front a a w.val i Q)) p := by
  apply reprice D hD ha hθ
  rintro ⟨x,y⟩
  rw [fixed_apply,fixed_apply]
  exact (front_value (net_pay hc a Q) hθ w.property hi y).trans
    (front_value (net_pay hc a Q) le_rfl w.property hi y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
