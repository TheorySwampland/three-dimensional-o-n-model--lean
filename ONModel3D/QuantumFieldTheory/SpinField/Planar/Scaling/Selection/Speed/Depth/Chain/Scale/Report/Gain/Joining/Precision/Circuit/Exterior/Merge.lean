module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Atom

/-! Both ways of assembling a packet transport exactly the same active nodes to the parent lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Register (Packet Isolated fine width_real position source zoom anchor)
open Turn
open Cluster (Scheme site)
open Initial.Window (shrink reduced)

variable {H δ q : ℝ} {a m k : ℕ} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (h : Room F u η γ)
    {w : Draw.Mark D} (hc : Draw.Cluster m H w)

local notation "v₀" => r*(1/2+δ)
open Report (vacuum tile)
open Raise (occupied mix attach Covered)
variable {B : Finset Site} (ht : 1/2+δ+u ≤ 1) (hd : Disjoint (Register.support D) B)
    (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (hy : Fits m u r δ Y D) (hb : Covered m Y B)

def packed (x : Fiber F (v₀) r (Register.support D)) :=
  (Circuit.place g hy hb).assemble (fun _ => mix g ht hd (x,vacant g hr hp B))

theorem fill_point (x : Fiber F (v₀) r (Register.support D)) :
    fill g ht hd hr hp hy hb η (Support.point η x) =
      Support.point η (packed g ht hd hr hp hy hb x) := by
  change squeeze g η hy hb (attach g η ht hd
    (N.product (Support.point η x) (Support.point η (vacant g hr hp B)))) = _
  rw [Parent.attach_point,squeeze_apply,Layout.product_point]
  rfl

theorem packed_nodes (x : Fiber F (v₀) r (Register.support D)) :
    nodes (packed g ht hd hr hp hy hb x).val =
      (nodes x.val).image (act (0,tile F m 0)) := by
  let L := Circuit.place g hy hb
  let z := mix g ht hd (x,vacant g hr hp B)
  change nodes (Placement.stack (L.family (fun _ => z))) = _
  have he : L.scale 0 = tile F m 0 := Subtype.ext Report.tile_zero.symm
  rw [Support.stack_one,Layout.family,he,show L.center 0 = 0 from rfl]
  refine (Initial.Place.nodes (0,tile F m 0) z.val).trans ?_
  change (nodes (Flow.join x.val (vacant g hr hp B).val)).image _ = _
  rw [nodes_join,vacant_nodes,union_empty]

theorem occupied_nodes (hD : Packet H D)
    (x : ∀ i, Fiber F (v₀) r (site hD i)) (z : Item) :
    z ∈ nodes ((occupied g hD).assemble x).val ↔ ∃ i, z ∈ nodes (x i).val := by
  rw [Turn.assembled]
  refine exists_congr fun i => ?_
  change z ∈ (nodes (x i).val).image (act (0,⟨1,one_pos⟩)) ↔ _
  rw [act_identity,image_id]

variable (k : ℕ) (hw : (width m:ℝ) = F.ratio.val^(a+k))

include hw in
theorem merge_nodes (x : ∀ i, Fiber F (v₀) r (site hc.1 i)) :
    nodes ((Draw.placement g hc.1 w).assemble (fun i => moved g h k D (x i))).val =
      (nodes ((occupied g hc.1).assemble x).val).image (act (0,tile F m 0)) := by
  ext z
  rw [Turn.assembled,mem_image]
  have he (i : Fin D.card) : (nodes (moved g h k D (x i)).val).image
      (act ((Draw.placement g hc.1 w).center i,(Draw.placement g hc.1 w).scale i)) =
      (nodes (x i).val).image (act (0,tile F m 0)) :=
    moved_nodes g h k hw D (x i)
  constructor
  · rintro ⟨i,hi⟩
    rw [he i] at hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact ⟨y,(occupied_nodes g hc.1 x _).mpr ⟨i,hy⟩,rfl⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨i,hi⟩ := (occupied_nodes g hc.1 x _).mp hy
  exact ⟨i,(he i).symm ▸ mem_image_of_mem _ hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
