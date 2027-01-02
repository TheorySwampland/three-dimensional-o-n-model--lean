module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Volume.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Display

/-! For a new site in the active part the entire raw local response reads the passive graph just once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site region cap)
open Acceleration.Start.Transfer.Bulk (Size)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r b d K : ℝ} {X Y U : Finset Site}
    {w z v : Flow.Family} {i : Item} {y : Space}

open Acceleration.Start.Transfer (Values)
open Acceleration.Start.Transfer.Bulk (ball domain display mass weight placed)
variable {a : Wide} {c δ k : ℝ} {P : Table.Map (Site × Fiber F u r X)}
    {Q : Table.Map (Site × Fiber F u r U)} {D D' : Set (Flow.Family × Space)}

theorem matched (h : Match δ a v k P Q)
    (hm : Room.Ample F T K) (hs : Contact.Setup F T u)
    (hb : Size F u r b) (hc : 1 ≤ c)
    (hw : Carrier F u r X w) (hz : Carrier F u r U z) (he : nodes z = nodes w ∪ nodes v)
    (hy : y ∈ region r X) (hD : (z,y) ∈ D' ↔ (w,y) ∈ D)
    {W : Values} (hW : Diamond.Natural F u r U W)
    (q : Transfer.Vector F) (A : Transfer.Dual F) (L : Table.Map ℕ) :
    Transfer.amount c z * display F T b r D' W (net c a Q) q A L z y =
      k * (Transfer.amount c w * display F T b r D W (net c a P) q A L w y) := by
  have hd := domain_added hs.fit hb h.remote hy he T
  have hr : (z,y) ∈ Transfer.Bulk.domain F T ∩ D' ↔ (w,y) ∈ Transfer.Bulk.domain F T ∩ D :=
    and_congr hd hD
  by_cases hu : (w,y) ∈ Transfer.Bulk.domain F T ∩ D
  · have hx : site r y ∈ X := hy
    have R := Transfer.Bulk.site_input hm hs hb hw hu.1
    have S := Transfer.Bulk.site_input hm hs hb hz (hd.mpr hu.1)
    have hq := ball_added hs.fit hb h.remote hy he T
    rw [insert_eq_of_mem hx] at R
    rw [insert_eq_of_mem (h.part hx),hq] at S
    have h₁ := (h.toSide.linked hs.fit (h.inside _ hx) c).localValue_eq hs h.remote h.part
      hW (h.symmetric.net hs.fit c _) q A L R S he
    rw [display,display,Set.indicator_of_mem hu,Set.indicator_of_mem (hr.mpr hu)]
    dsimp only
    rw [Transfer.Bulk.mass,Transfer.Bulk.mass,hq,h₁,mul_left_comm _ (k / Transfer.amount c v)]
    exact h.toSide.restore hs.fit hw hz he hc _ _
  simp only [display,Set.indicator_of_notMem hu,Set.indicator_of_notMem (mt hr.mp hu),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region
end
