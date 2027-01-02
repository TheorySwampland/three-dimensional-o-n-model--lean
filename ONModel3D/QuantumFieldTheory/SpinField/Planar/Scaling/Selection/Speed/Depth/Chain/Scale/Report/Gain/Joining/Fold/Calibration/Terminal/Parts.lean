module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Joint.Parts

/-! The measured graph splits exactly over the original disjoint slots after the common change of chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead

open Finset Network Network.Flow
open Letter.Period.Magnetic
open Initial.Place (act)
open Mark.Tree (nodes mem_nodes)
open Spherical
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Cluster (Scheme)
open Frozen.Native (Sample Location frame center sizeAt)
open Frozen.Native.Anchor (Room)
open Fair (SlotIndex)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ B : ℝ} {m j n : ℕ}
    {L : Finset SlotIndex} {M : Finset Site}
    {q : Sphere} (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (p : Sample F u r) {i : SlotIndex}

set_option maxHeartbeats 1200000

open Frozen.Native.Anchor (graph graph_nodes composed)
open Spherical.Atlas.Gap.Branch.Joint (Parts)

variable (g : Scheme F u r H δ m n) (hl : Location m j u r L M)
    (hq : Room F m j u r L q B)

include g hl in
theorem separate {h : SlotIndex} (hi : i ∈ L) (hh : h ∈ L) (hne : i ≠ h) :
    Disjoint (nodes (atom m j q pole hz p i).word) (nodes (atom m j q pole hz p h).word) := by
  refine disjoint_left.mpr fun b hb hc => ?_
  obtain ⟨k,hk⟩ := mem_nodes.mp hb
  obtain ⟨l,hl'⟩ := mem_nodes.mp hc
  obtain ⟨x,hx,h₁⟩ := ball (m := m) (j := j) (q := q) (i := i) pole hz p k
  obtain ⟨y,hy,h₂⟩ := ball (m := m) (j := j) (q := q) (i := h) pole hz p l
  rw [hk] at h₁
  rw [hl'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (hl.apart i hi h hh hne x hx y hy) q.2.property.le
  rw [mul_add,← norm_smul_of_nonneg q.2.property.le,smul_sub] at h₃
  have ht := norm_sub_le_norm_sub_add_norm_sub (q.2.val • Frozen.Native.center m j r i x + q.1) b.center
    (q.2.val • Frozen.Native.center m j r h y + q.1)
  rw [add_sub_add_right_eq_sub,norm_sub_rev _ b.center] at ht
  linarith only [h₁,h₂,h₃,ht,mul_nonneg (zero_le_one.trans g.protect) (b.last_pos F.ratio_ge).le]

theorem evaluation : Parts pole (Graph.single pole hz (graph g hl hq p).val)
    (atom m j q pole hz p) L := by
  refine ⟨fun _ => rfl,fun _ _ _ => rfl,
    Mark.Tree.injective g.protect F.ratio_ge (graph g hl hq p).property.1,
    fun i _ => Mark.Tree.injective g.protect F.ratio_ge
      (legal (m := m) (j := j) (q := q) (i := i) pole hz p),
    fun _ hi _ hh hne => separate pole hz p g hl hi hh hne,?_⟩
  change nodes (graph g hl hq p).val = _
  rw [graph_nodes,Frozen.Native.siteSet,biUnion_image]
  refine biUnion_congr rfl fun i _ => ?_
  change _ = nodes (Placement.place (lens m j q i).1 (lens m j q i).2 (p i).val)
  rw [image_image,Initial.Place.nodes (lens m j q i)]
  exact congrArg (fun f => (nodes (p i).val).image f)
    (funext fun b => (composed m j q i b).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead
end
