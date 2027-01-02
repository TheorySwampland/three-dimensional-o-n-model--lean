module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Exterior

/-! Translating an ordered drift and rotating an unordered one both count the original point occurrences. The sign comes from the original state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join)
open Acceleration.Start.Transfer (shoot)
open Acceleration.Start
open Acceleration.Support (Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Diamond (Gate Ready Natural)
open Network.Flow.Room (MarkAt)
variable {X Y : Finset Site} {u r : ℝ} {T : Tuning κ} {g : Gate F q}
open Transfer (Pair Values openValue)
variable {i j : Pair F} {W V P : Values}
    {d : Transfer.Vector F} {D : Transfer.Dual F}
open Transfer.Bulk (domain display mass ball site_input Size)
open Acceleration.Start.Local (region)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (site)
open Stress.Fixed.Construction.Mesh.Root (embed)
open MeasureTheory
variable {y y' : Space} {b K : ℝ}
set_option maxHeartbeats 700000
open Room (bottom socket)
open Contact (leg entry)
open Address (atPoint atMark)
open Network.Flow.Mark.Tree (mem_nodes)
open Acceleration.Support (Fiber slide)
variable {δ : ℝ}
variable (z : Point 2)
local notation "L₀" => displacement z
variable {G : Frame κ} {o : F.Tables}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ℓ : ℕ} (M : Motor F T ℓ o)
    (hp : G.period = F.period) (hl : G.long = F.long) (he : G.ends = F.ends)
    (hs : Contact.Setup G T u)
    {x : Fiber G u r X} {y₀ : Fiber G u r Y}
    (hm : y₀.val = (displacement z).family x.val)
    {J J' : Site → Values}
    (hJ : ∀ i ∈ nodes x.val, InOrder z G u r X (J (Address.report G u δ r X i))
      (J' (Address.report G u δ r Y ((displacement z).item i))))

include hm hJ in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem shift_drift : Address.driftAt δ x J = Address.driftAt δ y₀ J' := by
  rw [Address.driftAt,Address.driftAt,hm]
  refine sum_congr rfl fun m _ => ?_
  rw [(L₀).isPoint]
  split
  · rename_i hh
    rw [atPoint,atPoint,hm,(L₀).leg_item hh]
    exact hJ _ (leg_mem hh) x.val x.property
  rfl

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem point_drift (hf : Fit G) (x : Fiber G u r X) (δ : ℝ) (J : Site → Values) :
    Address.driftAt δ x J = ∑ i ∈ points x.val, J (Address.report G u δ r X i) x.val :=
  point_sum hf x.property.1 (fun i => J (Address.report G u δ r X i) x.val)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
