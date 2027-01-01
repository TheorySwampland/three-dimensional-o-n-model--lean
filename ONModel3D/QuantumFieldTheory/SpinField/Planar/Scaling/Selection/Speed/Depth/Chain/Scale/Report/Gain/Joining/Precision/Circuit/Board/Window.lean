module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Available

/-! The complete current region splits into its retained sites, mutually separated active supports and ordinary complement. -/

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
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)

def available (H : ℝ) (U B : Finset Site) :=
  distant (lattice H) (labels H U) B

def vacant (U B : Finset Site) (D : Finset (Finset Site)) :=
  U \ (B ∪ Register.support D)

theorem active_inside (hd : D ∈ packets H (available H U B)) :
    Register.support D ⊆ U := by
  intro x hx
  obtain ⟨Y,hY,hx⟩ := Register.mem_support.mp hx
  exact (mem_labels.mp (mem_filter.mp ((mem_packets.mp hd).1 hY)).1).1 hx

theorem active_away (hd : D ∈ packets H (available H U B)) :
    (lattice H).Apart B (Register.support D) := by
  refine Reference.Gas.Apart.flip ?_
  intro x hx
  obtain ⟨Y,hY,hx⟩ := Register.mem_support.mp hx
  exact (mem_filter.mp ((mem_packets.mp hd).1 hY)).2 x hx

include g in
theorem active_room (ha : (lattice H).Apart X Y) :
    RoomFor r (v₀) (v₀) (v₀) X Y (X ∪ Y) := by
  refine ⟨subset_union_left,subset_union_right,le_rfl,le_rfl,fun x hx y hy => ?_⟩
  have hd := (Register.apart_iff g.geometry.positive.le).mp ha x hx y hy
  rw [← smul_sub,← map_sub,norm_smul_of_nonneg g.geometry.step.le,embed_norm]
  exact (add_le_add g.room g.room).trans (by
    rw [← two_mul]
    exact g.geometry.margin.trans (mul_le_mul_of_nonneg_left hd.le g.geometry.step.le))

include g l in
theorem ordinary_room (hX : X ⊆ Z) (hY : Y ⊆ Z) (hd : Disjoint X Y) :
    RoomFor r (v₀) (r*u) (v₀) X Y Z := by
  refine ⟨hX,hY,le_rfl,Raise.narrow g,fun x hx y hy => ?_⟩
  have hn : x ≠ y := fun h => disjoint_left.mp hd hx (h.symm ▸ hy)
  rw [← mul_add,← smul_sub,norm_smul_of_nonneg g.geometry.step.le]
  exact mul_le_mul_of_nonneg_left (l.edge.trans (Start.spacing hn)) g.geometry.step.le

include g l in
theorem ready (hB : B ⊆ U) (hd : D ∈ packets H (available H U B)) :
    RoomFor r (v₀) (r*u) (v₀) (B ∪ Register.support D) (vacant U B D) U :=
  ordinary_room g l (union_subset hB (active_inside hd)) sdiff_subset
    (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
