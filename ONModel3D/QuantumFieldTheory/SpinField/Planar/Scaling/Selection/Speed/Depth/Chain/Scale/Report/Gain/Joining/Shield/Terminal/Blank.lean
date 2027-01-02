module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Background

/-! The empty packet and the sum over all unchanged letters both represent the actual unit measure. -/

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
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (d : Entries A F (r*(1/2+δ)) r) (W : A → Mass F u)

local notation "v₀" => r*(1/2+δ)

omit [Fintype A] in
theorem active_empty (h : Packet H ∅) (x : Raise.Touched A h) :
    Raise.active g η h d x =
      Support.point η (Support.unit F (v₀) r (Register.support ∅)) := by
  let L := Raise.occupied g h
  let z := fun j => Support.unit F (v₀) r (site h j)
  have he : (fun j => d (site h j) (x j)) = (fun j => Support.point η (z j)) :=
    funext fun j => Fin.elim0 j
  rw [Raise.active,he,L.product_point]
  exact congrArg (Support.point η) (Seed.assemble_unit L)

theorem idle_empty (B : Finset Site) (hu : ∑ a, W a = Report.vacuum F u η) :
    ∑ x, Raise.idle g η l.small l.lattice W B x =
      Support.point η (Support.unit F (r*u) r B) := by
  rw [Exterior.vacant_total g l.small l.lattice W B hu]
  exact congrArg (Support.point η) (Seed.assemble_unit (Raise.ordinary g l.small l.lattice B))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
