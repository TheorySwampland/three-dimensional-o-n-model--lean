module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Plain.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Price

/-! The whole board and the cylinder are separately tested in their ordinary entries. No estimate on the number of those entries is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (Packet)
open Parent (Length Entries)
open Cluster (Scheme site)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A] {B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
open Critical (Spacing)
open Letter.Period.Magnetic.Recovery.Seed (frameAt act_compose slot_nodes)
open Initial.Place (compose)
open Slot (Local)

variable (hp : 0 < u)

variable {T : Space F (r*u) r B →L[ℝ] ℝ}
    (ht : Reading η o Placement.empty T)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

open Initial (Separate product_tested)
open Function

theorem sites_tested (hT : Tested T) :
    Separate (fun x : Fin B.card → Mass F u => T (sites (B := B) g l η x)) := by
  intro W j
  let L := Raise.ordinary g l.small l.lattice B
  let X := fun k => Support.toSingle r (W k)
  have ht' := Turn.tested_slot L η g.protect g.small hT X j
  have he (a : Mass F u) :
      (fun k => Support.toSingle r (Function.update W j a k)) =
        Function.update X j (Support.toSingle r a) := by
    funext k
    by_cases hk : k = j <;> simp [hk,X]
  obtain ⟨f,hf⟩ := Turn.tested_reindex (Support.single (F := F) (u := u) r)
    Support.measurable_single ht'
  refine ⟨f,fun a => ?_⟩
  simp only [sites,he]
  exact hf _

theorem cylinder_tested (v : Table.Map F.Tone) (o : F.Tables) (η : Wide) :
    Separate (fun x : Fin B.card → Mass F u => Cylinder.read g.protect g.small η o v
      ((Cylinder.layout F B hp g.small).product η g.protect g.small x)) := by
  intro x i
  exact product_tested (Cylinder.layout F B hp g.small) η g.protect g.small x i
    ((Cylinder.reader g.protect g.small η).read F.ratio.property F.cost_pos F.period_pos
      (F.put o η.width v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
