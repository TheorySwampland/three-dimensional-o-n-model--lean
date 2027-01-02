module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Volume.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Crop

/-! Cropping the volume integral to the active sites gives the original measure on that part. The cap and the price have already been compared pointwise. -/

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

theorem display_crop (r : ℝ) (X : Finset Site) (F : Frame κ) (T : Tuning κ) (b : ℝ)
    (D : Set (Flow.Family × Space)) (W : Values) (P : Site → Values)
    (q : Transfer.Vector F) (A : Transfer.Dual F) (L : Table.Map ℕ) (w : Flow.Family) :
    display F T b r (crop r X D) W P q A L w =
    (region r X).indicator (display F T b r D W P q A L w) := by
  funext y
  by_cases hy : y ∈ region r X
  · simp only [display,crop,Set.indicator,Set.mem_inter_iff,Set.mem_preimage,hy,
      and_true,ite_true]
  have hn : (w,y) ∉ Transfer.Bulk.domain F T ∩ crop r X D := fun h => hy h.2.2
  rw [display,Set.indicator_of_notMem hn,Set.indicator_of_notMem hy]

theorem integral (h : Match δ a v k P Q)
    (hm : Room.Ample F T K) (hs : Contact.Setup F T u)
    (hb : Size F u r b) (hc : 1 ≤ c)
    (hw : Carrier F u r X w) (hz : Carrier F u r U z) (he : nodes z = nodes w ∪ nodes v)
    (hD : ∀ y ∈ region r X, (z,y) ∈ D' ↔ (w,y) ∈ D)
    {W : Values} (hW : Diamond.Natural F u r U W)
    (q : Transfer.Vector F) (A : Transfer.Dual F) (L : Table.Map ℕ) :
    Transfer.amount c z *
      (∫ y in region r U, display F T b r (crop r X D') W (net c a Q) q A L z y) =
      k * (Transfer.amount c w *
        (∫ y in region r X, display F T b r D W (net c a P) q A L w y)) := by
  have hu : region r X ⊆ region r U := fun _ hy => h.part hy
  rw [display_crop,setIntegral_indicator (Local.region_measurable ..),
    Set.inter_eq_self_of_subset_right hu,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul]
  exact setIntegral_congr_fun (Local.region_measurable ..)
    fun y hy => matched h hm hs hb hc hw hz he hy (hD y hy) hW q A L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region
end
